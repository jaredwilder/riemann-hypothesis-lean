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
namespace RB2_H_c61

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

theorem pt0 : ((-968181219/1000000000) ≤ Real.cos (869/256) ∧ Real.cos (869/256) ≤ (-9681812189/10000000000)) ∧ ((-156406331/625000000) ≤ Real.sin (869/256) ∧ Real.sin (869/256) ≤ (-500500259/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (139/256) 139 256 (11515159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 138 256 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-932640979/1000000000) ≤ Real.cos (2839/1024) ∧ Real.cos (2839/1024) ≤ (-9326409789/10000000000)) ∧ ((3608057709/10000000000) ≤ Real.sin (2839/1024) ∧ Real.sin (2839/1024) ≤ (360805771/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (139/256) 139 256 (2309925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 138 256 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((546723987/625000000) ≤ Real.cos (259/512) ∧ Real.cos (259/512) ≤ (8747583793/10000000000)) ∧ ((2422796823/5000000000) ≤ Real.sin (259/512) ∧ Real.sin (259/512) ≤ (4845593647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (139/256) 139 256 (3951755/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 138 256 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-221749957/250000000) ≤ Real.cos (7417/2048) ∧ Real.cos (7417/2048) ≤ (-8869998279/10000000000)) ∧ ((-18037881/39062500) ≤ Real.sin (7417/2048) ∧ Real.sin (7417/2048) ≤ (-923539507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (139/256) 139 256 (3500829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 138 256 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (139/256) 139 256 (1585433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 138 256 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (139/256) 139 256 (2916271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 138 256 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3628317951/5000000000) ≤ Real.cos (1997/512) ∧ Real.cos (1997/512) ≤ (-7256635901/10000000000)) ∧ ((-6880496741/10000000000) ≤ Real.sin (1997/512) ∧ Real.sin (1997/512) ≤ (-344024837/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (139/256) 139 256 (5424629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 138 256 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (139/256) 139 256 (5088571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 138 256 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (139/256) 139 256 (4805637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 138 256 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-4734192077/10000000000) ≤ Real.cos (4227/2048) ∧ Real.cos (4227/2048) ≤ (-1183548019/2500000000)) ∧ ((8808372459/10000000000) ≤ Real.sin (4227/2048) ∧ Real.sin (4227/2048) ≤ (440418623/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (139/256) 139 256 (1140817/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 138 256 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (139/256) 139 256 (1088173/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 138 256 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3111405219/10000000000) ≤ Real.cos (9003/2048) ∧ Real.cos (9003/2048) ≤ (-1555702609/5000000000)) ∧ ((-380145567/400000000) ≤ Real.sin (9003/2048) ∧ Real.sin (9003/2048) ≤ (-4751819587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (139/256) 139 256 (4167573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 138 256 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1316173777/2000000000) ≤ Real.cos (5561/1024) ∧ Real.cos (5561/1024) ≤ (3290434443/5000000000)) ∧ ((-3764709973/5000000000) ≤ Real.sin (5561/1024) ∧ Real.sin (5561/1024) ≤ (-1505883989/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (139/256) 139 256 (2001603/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 138 256 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2484658877/2500000000) ≤ Real.cos (227/2048) ∧ Real.cos (227/2048) ≤ (9938635509/10000000000)) ∧ ((553065149/5000000000) ≤ Real.sin (227/2048) ∧ Real.sin (227/2048) ≤ (1106130299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (139/256) 139 256 (241001/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 138 256 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((331244027/625000000) ≤ Real.cos (2073/2048) ∧ Real.cos (2073/2048) ≤ (5299904433/10000000000)) ∧ ((530002259/625000000) ≤ Real.sin (2073/2048) ∧ Real.sin (2073/2048) ≤ (1696007229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (139/256) 139 256 (116351/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 138 256 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-113461457/400000000) ≤ Real.cos (1903/1024) ∧ Real.cos (1903/1024) ≤ (-354567053/1250000000)) ∧ ((9589268017/10000000000) ≤ Real.sin (1903/1024) ∧ Real.sin (1903/1024) ≤ (4794634009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (139/256) 139 256 (900667/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 138 256 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4423714163/5000000000) ≤ Real.cos (5441/2048) ∧ Real.cos (5441/2048) ≤ (-353897133/400000000)) ∧ ((4660795213/10000000000) ≤ Real.sin (5441/2048) ∧ Real.sin (5441/2048) ≤ (2330397607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (139/256) 139 256 (109143/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 138 256 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (139/256) 139 256 (3391535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 138 256 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-1104311347/2000000000) ≤ Real.cos (8453/2048) ∧ Real.cos (8453/2048) ≤ (-2760778367/5000000000)) ∧ ((-8337410343/10000000000) ≤ Real.sin (8453/2048) ∧ Real.sin (8453/2048) ≤ (-4168705171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (139/256) 139 256 (1649191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 138 256 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((480282183/5000000000) ≤ Real.cos (1231/256) ∧ Real.cos (1231/256) ≤ (960564367/10000000000)) ∧ ((-9953758893/10000000000) ≤ Real.sin (1231/256) ∧ Real.sin (1231/256) ≤ (-2488439723/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (139/256) 139 256 (1606075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 138 256 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1696963051/2500000000) ≤ Real.cos (11179/2048) ∧ Real.cos (11179/2048) ≤ (1357570441/2000000000)) ∧ ((-1835842151/2500000000) ≤ Real.sin (11179/2048) ∧ Real.sin (11179/2048) ≤ (-7343368603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (139/256) 139 256 (3132031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 138 256 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((979247093/1000000000) ≤ Real.cos (6225/1024) ∧ Real.cos (6225/1024) ≤ (9792470931/10000000000)) ∧ ((-126668753/625000000) ≤ Real.sin (6225/1024) ∧ Real.sin (6225/1024) ≤ (-2026700047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (139/256) 139 256 (3057341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 138 256 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-373617303/400000000) ≤ Real.cos (2843/1024) ∧ Real.cos (2843/1024) ≤ (-4670216287/5000000000)) ∧ ((1785799493/5000000000) ≤ Real.sin (2843/1024) ∧ Real.sin (2843/1024) ≤ (3571598987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((4361909741/5000000000) ≤ Real.cos (523/1024) ∧ Real.cos (523/1024) ≤ (8723819483/10000000000)) ∧ ((1222062131/2500000000) ≤ Real.sin (523/1024) ∧ Real.sin (523/1024) ≤ (195529941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-8845068369/10000000000) ≤ Real.cos (1857/512) ∧ Real.cos (1857/512) ≤ (-552816773/625000000)) ∧ ((-1166318073/2500000000) ≤ Real.sin (1857/512) ∧ Real.sin (1857/512) ≤ (-4665272291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((4969597023/5000000000) ≤ Real.cos (6321/1024) ∧ Real.cos (6321/1024) ≤ (9939194047/10000000000)) ∧ ((-1101100223/10000000000) ≤ Real.sin (6321/1024) ∧ Real.sin (6321/1024) ≤ (-550550111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-45438717/100000000) ≤ Real.cos (4183/2048) ∧ Real.cos (4183/2048) ≤ (-4543871699/10000000000)) ∧ ((8908042993/10000000000) ≤ Real.sin (4183/2048) ∧ Real.sin (4183/2048) ≤ (4454021497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-1801511863/2500000000) ≤ Real.cos (8003/2048) ∧ Real.cos (8003/2048) ≤ (-7206047451/10000000000)) ∧ ((-3466730453/5000000000) ≤ Real.sin (8003/2048) ∧ Real.sin (8003/2048) ≤ (-1386692181/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((232671169/312500000) ≤ Real.cos (11371/2048) ∧ Real.cos (11371/2048) ≤ (7445477409/10000000000)) ∧ ((-3337846093/5000000000) ≤ Real.sin (11371/2048) ∧ Real.sin (11371/2048) ≤ (-1335138437/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((59038487/80000000) ≤ Real.cos (1517/2048) ∧ Real.cos (1517/2048) ≤ (1844952719/2500000000)) ∧ ((843526743/1250000000) ≤ Real.sin (1517/2048) ∧ Real.sin (1517/2048) ≤ (1349642789/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-600357789/1250000000) ≤ Real.cos (4243/2048) ∧ Real.cos (4243/2048) ≤ (-4802862311/10000000000)) ∧ ((175422363/200000000) ≤ Real.sin (4243/2048) ∧ Real.sin (4243/2048) ≤ (8771118151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-9895017961/10000000000) ≤ Real.cos (6731/2048) ∧ Real.cos (6731/2048) ≤ (-247375449/250000000)) ∧ ((-722602857/5000000000) ≤ Real.sin (6731/2048) ∧ Real.sin (6731/2048) ≤ (-1445205713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-1513879021/5000000000) ≤ Real.cos (9021/2048) ∧ Real.cos (9021/2048) ≤ (-3027758041/10000000000)) ∧ ((-4765309047/5000000000) ≤ Real.sin (9021/2048) ∧ Real.sin (9021/2048) ≤ (-9530618093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((6646790399/10000000000) ≤ Real.cos (2785/512) ∧ Real.cos (2785/512) ≤ (1038561/1562500)) ∧ ((-747129021/1000000000) ≤ Real.sin (2785/512) ∧ Real.sin (2785/512) ≤ (-7471290209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((4963973001/5000000000) ≤ Real.cos (123/1024) ∧ Real.cos (123/1024) ≤ (9927946003/10000000000)) ∧ ((149785689/1250000000) ≤ Real.sin (123/1024) ∧ Real.sin (123/1024) ≤ (1198285513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((2612584561/5000000000) ≤ Real.cos (2091/2048) ∧ Real.cos (2091/2048) ≤ (5225169123/10000000000)) ∧ ((4263144603/5000000000) ≤ Real.sin (2091/2048) ∧ Real.sin (2091/2048) ≤ (8526289207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-2925376017/10000000000) ≤ Real.cos (3825/2048) ∧ Real.cos (3825/2048) ≤ (-182836001/625000000)) ∧ ((2390635051/2500000000) ≤ Real.sin (3825/2048) ∧ Real.sin (3825/2048) ≤ (1912508041/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-5435776937/10000000000) ≤ Real.cos (4237/1024) ∧ Real.cos (4237/1024) ≤ (-679472117/1250000000)) ∧ ((-2098397143/2500000000) ≤ Real.sin (4237/1024) ∧ Real.sin (4237/1024) ≤ (-8393588571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((1062576991/10000000000) ≤ Real.cos (9869/2048) ∧ Real.cos (9869/2048) ≤ (33205531/312500000)) ∧ ((-2485846563/2500000000) ≤ Real.sin (9869/2048) ∧ Real.sin (9869/2048) ≤ (-9943386251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((1372558451/2000000000) ≤ Real.cos (175/32) ∧ Real.cos (175/32) ≤ (107231129/156250000)) ∧ ((-7273381777/10000000000) ≤ Real.sin (175/32) ∧ Real.sin (175/32) ≤ (-454586361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((9812737359/10000000000) ≤ Real.cos (12471/2048) ∧ Real.cos (12471/2048) ≤ (122659217/125000000)) ∧ ((-1926184183/10000000000) ≤ Real.sin (12471/2048) ∧ Real.sin (12471/2048) ≤ (-963092091/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 140 256 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((2:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2878791/4194304) :=
  rpow_hi 2 (by norm_num) (139/256) 139 256 (2878791/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 140 256 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((3:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (9239705/16777216) :=
  rpow_hi 3 (by norm_num) (139/256) 139 256 (9239705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 140 256 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((4:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7903515/16777216) :=
  rpow_hi 4 (by norm_num) (139/256) 139 256 (7903515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 140 256 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((5:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7001663/16777216) :=
  rpow_hi 5 (by norm_num) (139/256) 139 256 (7001663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 140 256 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((6:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (6341737/16777216) :=
  rpow_hi 6 (by norm_num) (139/256) 139 256 (6341737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 140 256 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((7:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (5832547/16777216) :=
  rpow_hi 7 (by norm_num) (139/256) 139 256 (5832547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 140 256 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((8:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2712317/8388608) :=
  rpow_hi 8 (by norm_num) (139/256) 139 256 (2712317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 140 256 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((9:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (79509/262144) :=
  rpow_hi 9 (by norm_num) (139/256) 139 256 (79509/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 140 256 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((10:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2402821/8388608) :=
  rpow_hi 10 (by norm_num) (139/256) 139 256 (2402821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 140 256 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((11:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4563273/16777216) :=
  rpow_hi 11 (by norm_num) (139/256) 139 256 (4563273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 140 256 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((12:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4352697/16777216) :=
  rpow_hi 12 (by norm_num) (139/256) 139 256 (4352697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 140 256 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((13:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2083789/8388608) :=
  rpow_hi 13 (by norm_num) (139/256) 139 256 (2083789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 140 256 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((14:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4003211/16777216) :=
  rpow_hi 14 (by norm_num) (139/256) 139 256 (4003211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 140 256 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((15:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3856021/16777216) :=
  rpow_hi 15 (by norm_num) (139/256) 139 256 (3856021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 140 256 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((16:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3723237/16777216) :=
  rpow_hi 16 (by norm_num) (139/256) 139 256 (3723237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 140 256 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((17:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3602673/16777216) :=
  rpow_hi 17 (by norm_num) (139/256) 139 256 (3602673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 140 256 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((18:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3492581/16777216) :=
  rpow_hi 18 (by norm_num) (139/256) 139 256 (3492581/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 140 256 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((19:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (847885/4194304) :=
  rpow_hi 19 (by norm_num) (139/256) 139 256 (847885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 140 256 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((20:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3298387/16777216) :=
  rpow_hi 20 (by norm_num) (139/256) 139 256 (3298387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (35/64) 140 256 (3174175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((21:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3212155/16777216) :=
  rpow_hi 21 (by norm_num) (139/256) 139 256 (3212155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (35/64) 140 256 (3094441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((22:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (783009/4194304) :=
  rpow_hi 22 (by norm_num) (139/256) 139 256 (783009/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (35/64) 140 256 (3020123/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((23:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (1528673/8388608) :=
  rpow_hi 23 (by norm_num) (139/256) 139 256 (1528673/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-4834738789/5000000000) ≤ Real.cos (3481/1024) ∧ Real.cos (3481/1024) ≤ (-9669477577/10000000000)) ∧ ((-2549745749/10000000000) ≤ Real.sin (3481/1024) ∧ Real.sin (3481/1024) ≤ (-637436437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-1870517121/2000000000) ≤ Real.cos (5693/2048) ∧ Real.cos (5693/2048) ≤ (-2338146401/2500000000)) ∧ ((3539652879/10000000000) ≤ Real.sin (5693/2048) ∧ Real.sin (5693/2048) ≤ (44245661/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((4351126877/5000000000) ≤ Real.cos (1055/2048) ∧ Real.cos (1055/2048) ≤ (1740450751/2000000000)) ∧ ((4926538297/10000000000) ≤ Real.sin (1055/2048) ∧ Real.sin (1055/2048) ≤ (2463269149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-8819883291/10000000000) ≤ Real.cos (7439/2048) ∧ Real.cos (7439/2048) ≤ (-881988329/1000000000)) ∧ ((-2356356231/5000000000) ≤ Real.sin (7439/2048) ∧ Real.sin (7439/2048) ≤ (-4712712461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((9945983167/10000000000) ≤ Real.cos (12655/2048) ∧ Real.cos (12655/2048) ≤ (155405987/156250000)) ∧ ((-1037987877/10000000000) ≤ Real.sin (12655/2048) ∧ Real.sin (12655/2048) ≤ (-259496969/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-1151164971/2500000000) ≤ Real.cos (4197/2048) ∧ Real.cos (4197/2048) ≤ (-4604659883/10000000000)) ∧ ((2219193369/2500000000) ≤ Real.sin (4197/2048) ∧ Real.sin (4197/2048) ≤ (8876773477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-7158482747/10000000000) ≤ Real.cos (8017/2048) ∧ Real.cos (8017/2048) ≤ (-3579241373/5000000000)) ∧ ((-1745639653/2500000000) ≤ Real.sin (8017/2048) ∧ Real.sin (8017/2048) ≤ (-6982558611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((3747085749/5000000000) ≤ Real.cos (5693/1024) ∧ Real.cos (5693/1024) ≤ (7494171499/10000000000)) ∧ ((-6620981313/10000000000) ≤ Real.sin (5693/1024) ∧ Real.sin (5693/1024) ≤ (-103452833/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((7330187981/10000000000) ≤ Real.cos (383/512) ∧ Real.cos (383/512) ≤ (3665093991/5000000000)) ∧ ((6802083809/10000000000) ≤ Real.sin (383/512) ∧ Real.sin (383/512) ≤ (680208381/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-1217809851/2500000000) ≤ Real.cos (4259/2048) ∧ Real.cos (4259/2048) ≤ (-4871239403/10000000000)) ∧ ((4366664249/5000000000) ≤ Real.sin (4259/2048) ∧ Real.sin (4259/2048) ≤ (8733328499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-9882680867/10000000000) ≤ Real.cos (1687/512) ∧ Real.cos (1687/512) ≤ (-4941340433/5000000000)) ∧ ((-1527291361/10000000000) ≤ Real.sin (1687/512) ∧ Real.sin (1687/512) ≤ (-9545571/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-368567883/1250000000) ≤ Real.cos (4519/1024) ∧ Real.cos (4519/1024) ≤ (-2948543063/10000000000)) ∧ ((-477771111/500000000) ≤ Real.sin (4519/1024) ∧ Real.sin (4519/1024) ≤ (-9555422219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((6712198467/10000000000) ≤ Real.cos (5579/1024) ∧ Real.cos (5579/1024) ≤ (1678049617/2500000000)) ∧ ((-3706291669/5000000000) ≤ Real.sin (5579/1024) ∧ Real.sin (5579/1024) ≤ (-7412583337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((9917030879/10000000000) ≤ Real.cos (33/256) ∧ Real.cos (33/256) ≤ (61981443/62500000)) ∧ ((321373861/2500000000) ≤ Real.sin (33/256) ∧ Real.sin (33/256) ≤ (257099089/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((64323051/125000000) ≤ Real.cos (1055/1024) ∧ Real.cos (1055/1024) ≤ (5145844081/10000000000)) ∧ ((8574397279/10000000000) ≤ Real.sin (1055/1024) ∧ Real.sin (1055/1024) ≤ (53589983/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-120558553/400000000) ≤ Real.cos (961/512) ∧ Real.cos (961/512) ≤ (-188372739/625000000)) ∧ ((4767494679/5000000000) ≤ Real.sin (961/512) ∧ Real.sin (961/512) ≤ (9534989359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-2233643549/2500000000) ≤ Real.cos (685/256) ∧ Real.cos (685/256) ≤ (-1786914839/2000000000)) ∧ ((4491479037/10000000000) ≤ Real.sin (685/256) ∧ Real.sin (685/256) ≤ (2245739519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-9585089951/10000000000) ≤ Real.cos (3513/1024) ∧ Real.cos (3513/1024) ≤ (-191701799/200000000)) ∧ ((-2850622853/10000000000) ≤ Real.sin (3513/1024) ∧ Real.sin (3513/1024) ≤ (-712655713/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-1070710081/2000000000) ≤ Real.cos (4247/1024) ∧ Real.cos (4247/1024) ≤ (-1338387601/2500000000)) ∧ ((-8446271253/10000000000) ≤ Real.sin (4247/1024) ∧ Real.sin (4247/1024) ≤ (-2111567813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((582238947/5000000000) ≤ Real.cos (4945/1024) ∧ Real.cos (4945/1024) ≤ (232895579/2000000000)) ∧ ((-4965984073/5000000000) ≤ Real.sin (4945/1024) ∧ Real.sin (4945/1024) ≤ (-1986393629/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((1733373251/2500000000) ≤ Real.cos (2805/512) ∧ Real.cos (2805/512) ≤ (1386698601/2000000000)) ∧ ((-7206016567/10000000000) ≤ Real.sin (2805/512) ∧ Real.sin (2805/512) ≤ (-3603008283/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((9831972061/10000000000) ≤ Real.cos (3123/512) ∧ Real.cos (3123/512) ≤ (4915986031/5000000000)) ∧ ((-456366449/2500000000) ≤ Real.sin (3123/512) ∧ Real.sin (3123/512) ≤ (-365093159/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((71614741/78125000) ≤ Real.cos (421/1024) ∧ Real.cos (421/1024) ≤ (9166686849/10000000000)) ∧ ((3996479979/10000000000) ≤ Real.sin (421/1024) ∧ Real.sin (421/1024) ≤ (199823999/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (139/256) 139 256 (746875/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 138 256 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((-4832239583/5000000000) ≤ Real.cos (3483/1024) ∧ Real.cos (3483/1024) ≤ (-1932895833/2000000000)) ∧ ((-642156643/2500000000) ≤ Real.sin (3483/1024) ∧ Real.sin (3483/1024) ≤ (-2568626571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-4682314687/5000000000) ≤ Real.cos (1425/512) ∧ Real.cos (1425/512) ≤ (-9364629373/10000000000)) ∧ ((175383271/500000000) ≤ Real.sin (1425/512) ∧ Real.sin (1425/512) ≤ (3507665421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((271266249/312500000) ≤ Real.cos (133/256) ∧ Real.cos (133/256) ≤ (8680519969/10000000000)) ∧ ((496473293/1000000000) ≤ Real.sin (133/256) ∧ Real.sin (133/256) ≤ (4964732931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-2198610943/2500000000) ≤ Real.cos (3725/1024) ∧ Real.cos (3725/1024) ≤ (-8794443771/10000000000)) ∧ ((-4760016677/10000000000) ≤ Real.sin (3725/1024) ∧ Real.sin (3725/1024) ≤ (-1190004169/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((9951894359/10000000000) ≤ Real.cos (12667/2048) ∧ Real.cos (12667/2048) ≤ (248797359/250000000)) ∧ ((-979693147/10000000000) ≤ Real.sin (12667/2048) ∧ Real.sin (12667/2048) ≤ (-489846573/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-932182689/2000000000) ≤ Real.cos (2105/1024) ∧ Real.cos (2105/1024) ≤ (-1165228361/2500000000)) ∧ ((221184151/250000000) ≤ Real.sin (2105/1024) ∧ Real.sin (2105/1024) ≤ (8847366041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-7110583527/10000000000) ≤ Real.cos (8031/2048) ∧ Real.cos (8031/2048) ≤ (-3555291763/5000000000)) ∧ ((-281253201/400000000) ≤ Real.sin (8031/2048) ∧ Real.sin (8031/2048) ≤ (-878916253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((1885615893/2500000000) ≤ Real.cos (11401/2048) ∧ Real.cos (11401/2048) ≤ (7542463573/10000000000)) ∧ ((-1313183053/2000000000) ≤ Real.sin (11401/2048) ∧ Real.sin (11401/2048) ≤ (-51296213/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((7276823543/10000000000) ≤ Real.cos (387/512) ∧ Real.cos (387/512) ≤ (909602943/1250000000)) ∧ ((3429571369/5000000000) ≤ Real.sin (387/512) ∧ Real.sin (387/512) ≤ (6859142739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-986966283/1000000000) ≤ Real.cos (6765/2048) ∧ Real.cos (6765/2048) ≤ (-9869662829/10000000000)) ∧ ((-804635887/5000000000) ≤ Real.sin (6765/2048) ∧ Real.sin (6765/2048) ≤ (-1609271773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((-717281231/2500000000) ≤ Real.cos (9055/2048) ∧ Real.cos (9055/2048) ≤ (-2869124923/10000000000)) ∧ ((-4789783977/5000000000) ≤ Real.sin (9055/2048) ∧ Real.sin (9055/2048) ≤ (-9579567953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((3388544019/5000000000) ≤ Real.cos (1397/256) ∧ Real.cos (1397/256) ≤ (6777088039/10000000000)) ∧ ((-1470660773/2000000000) ≤ Real.sin (1397/256) ∧ Real.sin (1397/256) ≤ (-919162983/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((9905349693/10000000000) ≤ Real.cos (141/1024) ∧ Real.cos (141/1024) ≤ (4952674847/5000000000)) ∧ ((343151519/2500000000) ≤ Real.sin (141/1024) ∧ Real.sin (141/1024) ≤ (1372606077/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((2533038071/5000000000) ≤ Real.cos (2129/2048) ∧ Real.cos (2129/2048) ≤ (5066076143/10000000000)) ∧ ((4310883683/5000000000) ≤ Real.sin (2129/2048) ∧ Real.sin (2129/2048) ≤ (8621767367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-606823/1953125) ≤ Real.cos (483/256) ∧ Real.cos (483/256) ≤ (-3106933759/10000000000)) ∧ ((380204077/400000000) ≤ Real.sin (483/256) ∧ Real.sin (483/256) ≤ (4752550963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-89758581/100000000) ≤ Real.cos (5499/2048) ∧ Real.cos (5499/2048) ≤ (-8975858099/10000000000)) ∧ ((4408397823/10000000000) ≤ Real.sin (5499/2048) ∧ Real.sin (5499/2048) ≤ (4305076/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-955679523/1000000000) ≤ Real.cos (3523/1024) ∧ Real.cos (3523/1024) ≤ (-9556795229/10000000000)) ∧ ((-368011229/1250000000) ≤ Real.sin (3523/1024) ∧ Real.sin (3523/1024) ≤ (-2944089831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((630706351/5000000000) ≤ Real.cos (4955/1024) ∧ Real.cos (4955/1024) ≤ (1261412703/10000000000)) ∧ ((-4960061441/5000000000) ≤ Real.sin (4955/1024) ∧ Real.sin (4955/1024) ≤ (-9920122881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((1751754257/2500000000) ≤ Real.cos (11241/2048) ∧ Real.cos (11241/2048) ≤ (7007017029/10000000000)) ∧ ((-17836359/25000000) ≤ Real.sin (11241/2048) ∧ Real.sin (11241/2048) ≤ (-7134543599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((4925086507/5000000000) ≤ Real.cos (12513/2048) ∧ Real.cos (12513/2048) ≤ (1970034603/2000000000)) ∧ ((-1724555477/10000000000) ≤ Real.sin (12513/2048) ∧ Real.sin (12513/2048) ≤ (-431138869/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((4562613067/5000000000) ≤ Real.cos (863/2048) ∧ Real.cos (863/2048) ≤ (1825045227/2000000000)) ∧ ((4090262581/10000000000) ≤ Real.sin (863/2048) ∧ Real.sin (863/2048) ≤ (2045131291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((5472684781/10000000000) ≤ Real.cos (2031/2048) ∧ Real.cos (2031/2048) ≤ (2736342391/5000000000)) ∧ ((8369571153/10000000000) ≤ Real.sin (2031/2048) ∧ Real.sin (2031/2048) ≤ (4184785577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (139/256) 139 256 (2922011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((25:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (739747/4194304) :=
  rpow_hi 25 (by norm_num) (69/128) 138 256 (739747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (35/64) 140 256 (1475321/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((24:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2987505/16777216) :=
  rpow_hi 24 (by norm_num) (139/256) 139 256 (2987505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (141/256) 141 256 (5726485/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 140 256 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (141/256) 141 256 (9160735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 140 256 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (141/256) 141 256 (7818373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 140 256 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (141/256) 141 256 (1728543/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 140 256 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (141/256) 141 256 (3126789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 140 256 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (141/256) 141 256 (179517/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 140 256 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (141/256) 141 256 (5337215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 140 256 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (141/256) 141 256 (5001967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 140 256 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (141/256) 141 256 (4719961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 140 256 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (141/256) 141 256 (4478577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 140 256 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (141/256) 141 256 (4269007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 140 256 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt217 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp218 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (141/256) 141 256 (4084891/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 140 256 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp221 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (141/256) 141 256 (1960757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 140 256 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp224 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (141/256) 141 256 (943823/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 140 256 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp227 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (141/256) 141 256 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 140 256 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt229 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp230 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (141/256) 141 256 (3523801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 140 256 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt232 : ((-2171352089/2500000000) ≤ Real.cos (1343/512) ∧ Real.cos (1343/512) ≤ (-1737081671/2000000000)) ∧ ((1239044029/2500000000) ≤ Real.sin (1343/512) ∧ Real.sin (1343/512) ≤ (4956176117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp233 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (141/256) 141 256 (1707297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 140 256 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt235 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp236 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (141/256) 141 256 (3314409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 140 256 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt238 : ((-1450811591/2500000000) ≤ Real.cos (8383/2048) ∧ Real.cos (8383/2048) ≤ (-5803246363/10000000000)) ∧ ((-254495387/312500000) ≤ Real.sin (8383/2048) ∧ Real.sin (8383/2048) ≤ (-8143852383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp239 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (141/256) 141 256 (1611041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 140 256 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt241 : ((122995941/2000000000) ≤ Real.cos (9777/2048) ∧ Real.cos (9777/2048) ≤ (307489853/5000000000)) ∧ ((-1996214417/2000000000) ≤ Real.sin (9777/2048) ∧ Real.sin (9777/2048) ≤ (-2495268021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp242 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (141/256) 141 256 (3136649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 140 256 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt244 : ((6521845059/10000000000) ≤ Real.cos (5553/1024) ∧ Real.cos (5553/1024) ≤ (326092253/500000000)) ∧ ((-7580602683/10000000000) ≤ Real.sin (5553/1024) ∧ Real.sin (5553/1024) ≤ (-3790301341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp245 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (141/256) 141 256 (1528651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((22:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1547223/8388608) :=
  rpow_hi 22 (by norm_num) (35/64) 140 256 (1547223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt247 : ((4856432379/5000000000) ≤ Real.cos (1547/256) ∧ Real.cos (1547/256) ≤ (9712864759/10000000000)) ∧ ((-2379129711/10000000000) ≤ Real.sin (1547/256) ∧ Real.sin (1547/256) ≤ (-237912971/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp248 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (141/256) 141 256 (1491679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((23:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (94379/524288) :=
  rpow_hi 23 (by norm_num) (35/64) 140 256 (94379/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt250 : ((93816141/100000000) ≤ Real.cos (181/512) ∧ Real.cos (181/512) ≤ (9381614101/10000000000)) ∧ ((1730990819/5000000000) ≤ Real.sin (181/512) ∧ Real.sin (181/512) ≤ (3461981639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp251 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (141/256) 141 256 (1457119/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((24:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2950647/16777216) :=
  rpow_hi 24 (by norm_num) (35/64) 140 256 (2950647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt253 : ((188609059/312500000) ≤ Real.cos (945/1024) ∧ Real.cos (945/1024) ≤ (6035489889/10000000000)) ∧ ((797325917/1000000000) ≤ Real.sin (945/1024) ∧ Real.sin (945/1024) ≤ (7973259171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp254 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (141/256) 141 256 (1424723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((25:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2885505/16777216) :=
  rpow_hi 25 (by norm_num) (35/64) 140 256 (2885505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt256 : ((1004119777/10000000000) ≤ Real.cos (3011/2048) ∧ Real.cos (3011/2048) ≤ (502059889/5000000000)) ∧ ((9716269/9765625) ≤ Real.sin (3011/2048) ∧ Real.sin (3011/2048) ≤ (9949459457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp257 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (141/256) 141 256 (348569/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((26:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2824273/16777216) :=
  rpow_hi 26 (by norm_num) (35/64) 140 256 (2824273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 142 256 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((2:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (11452975/16777216) :=
  rpow_hi 2 (by norm_num) (141/256) 141 256 (11452975/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 142 256 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((3:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2290185/4194304) :=
  rpow_hi 3 (by norm_num) (141/256) 141 256 (2290185/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 142 256 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((4:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3909189/8388608) :=
  rpow_hi 4 (by norm_num) (141/256) 141 256 (3909189/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 142 256 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((5:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6914177/16777216) :=
  rpow_hi 5 (by norm_num) (141/256) 141 256 (6914177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 142 256 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((6:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6253583/16777216) :=
  rpow_hi 6 (by norm_num) (141/256) 141 256 (6253583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 142 256 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((7:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (5744549/16777216) :=
  rpow_hi 7 (by norm_num) (141/256) 141 256 (5744549/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 142 256 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((8:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1334305/4194304) :=
  rpow_hi 8 (by norm_num) (141/256) 141 256 (1334305/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 142 256 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((9:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1250493/4194304) :=
  rpow_hi 9 (by norm_num) (141/256) 141 256 (1250493/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 142 256 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((10:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2359983/8388608) :=
  rpow_hi 10 (by norm_num) (141/256) 141 256 (2359983/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 142 256 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((11:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2239291/8388608) :=
  rpow_hi 11 (by norm_num) (141/256) 141 256 (2239291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 142 256 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((12:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1067253/4194304) :=
  rpow_hi 12 (by norm_num) (141/256) 141 256 (1067253/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 142 256 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((13:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (127653/524288) :=
  rpow_hi 13 (by norm_num) (141/256) 141 256 (127653/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 142 256 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((14:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3921519/16777216) :=
  rpow_hi 14 (by norm_num) (141/256) 141 256 (3921519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 142 256 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((15:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3775297/16777216) :=
  rpow_hi 15 (by norm_num) (141/256) 141 256 (3775297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 142 256 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((16:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (56929/262144) :=
  rpow_hi 16 (by norm_num) (141/256) 141 256 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 142 256 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((17:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1761903/8388608) :=
  rpow_hi 17 (by norm_num) (141/256) 141 256 (1761903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 142 256 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((18:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3414599/16777216) :=
  rpow_hi 18 (by norm_num) (141/256) 141 256 (3414599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 142 256 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((19:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1657207/8388608) :=
  rpow_hi 19 (by norm_num) (141/256) 141 256 (1657207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 142 256 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((20:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3222087/16777216) :=
  rpow_hi 20 (by norm_num) (141/256) 141 256 (3222087/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 142 256 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((21:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1568327/8388608) :=
  rpow_hi 21 (by norm_num) (141/256) 141 256 (1568327/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (71/128) 142 256 (3020609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((22:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3057307/16777216) :=
  rpow_hi 22 (by norm_num) (141/256) 141 256 (3057307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (71/128) 142 256 (2947041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((23:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2983363/16777216) :=
  rpow_hi 23 (by norm_num) (141/256) 141 256 (2983363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (71/128) 142 256 (719571/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((24:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2914243/16777216) :=
  rpow_hi 24 (by norm_num) (141/256) 141 256 (2914243/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (71/128) 142 256 (1406921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((25:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2849451/16777216) :=
  rpow_hi 25 (by norm_num) (141/256) 141 256 (2849451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (71/128) 142 256 (2753287/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((26:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2788557/16777216) :=
  rpow_hi 26 (by norm_num) (141/256) 141 256 (2788557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6665292717/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6643085783/10000000000) := imul_px (-6665292717/10000000000) (-6643085783/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-216296093/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1709527811/10000000000) := imul_px (-216296093/1250000000) (-1709527811/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3334707283/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3356914217/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-216296093/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1709527811/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2581117167/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1026502777/2000000000) := imul_px (-2581117167/5000000000) (-1026502777/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (494308089/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1002738571/5000000000) := imul_nn (494308089/2500000000) (1002738571/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1827527051/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-443899917/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (61715903/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (295949331/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4115258499/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4148864719/10000000000) := imul_nn (4115258499/10000000000) (4148864719/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (45451759/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1152618961/5000000000) := imul_nn (45451759/200000000) (1152618961/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (285966431/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2373265051/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1259725781/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2601187253/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1865121847/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-739316039/2000000000) := imul_px (-1865121847/5000000000) (-739316039/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-974595293/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1917239549/10000000000) := imul_px (-974595293/5000000000) (-1917239549/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-721256123/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-165414393/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (35641311/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (85493463/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (469136199/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1891116513/5000000000) := imul_nn (469136199/1250000000) (1891116513/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-45312707/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-213234299/5000000000) := imul_px (-45312707/1000000000) (-213234299/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1155288673/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1229458941/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (58566953/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (128739553/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-316457327/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1549631859/10000000000) := imul_px (-316457327/2000000000) (-1549631859/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3101610689/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1567875377/5000000000) := imul_nn (3101610689/10000000000) (1567875377/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (728290711/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (909286023/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (643748919/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (169661493/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2373671099/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-46762783/200000000) := imul_px (-2373671099/10000000000) (-46762783/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-28143879/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2216075889/10000000000) := imul_px (-28143879/125000000) (-2216075889/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-411345097/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1428853127/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (38689371/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1177153971/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (447102999/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2270558483/10000000000) := imul_nn (447102999/2000000000) (2270558483/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-516873467/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2032640951/10000000000) := imul_px (-516873467/2500000000) (-2032640951/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (590134607/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (210426339/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1100259593/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-42774349/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2121442511/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (269454903/1250000000) := imul_nn (2121442511/10000000000) (269454903/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (190809583/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1942027823/10000000000) := imul_nn (190809583/1000000000) (1942027823/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1355788559/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (149867229/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (807836237/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1086540843/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1309938613/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1277588519/10000000000) := imul_px (-1309938613/10000000000) (-1277588519/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (298797159/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2423814701/10000000000) := imul_nn (298797159/1250000000) (2423814701/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (280327701/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1719756061/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3198213509/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (438794443/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1298320927/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2568461679/10000000000) := imul_px (-1298320927/5000000000) (-2568461679/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-184782883/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-171878491/5000000000) := imul_px (-184782883/5000000000) (-171878491/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1195003349/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-424352809/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2828647743/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1583299281/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-395564643/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-762539053/10000000000) := imul_px (-395564643/5000000000) (-762539053/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2387964439/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-294669673/1250000000) := imul_px (-2387964439/10000000000) (-294669673/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-397226527/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1611244671/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (55085413/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (404620589/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (31241709/200000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1594774119/10000000000) := imul_nn (31241709/200000000) (1594774119/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-364482973/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1789444229/10000000000) := imul_px (-364482973/2000000000) (-1789444229/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-84809437/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2058819/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1381731561/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-980203051/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1141536317/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2309732529/10000000000) := imul_nn (1141536317/5000000000) (2309732529/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (7617673/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (522471/19531250) := imul_nn (7617673/312500000) (522471/19531250) hp15 hs15 (by norm_num)
  have hS15 : (1859025449/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2293261977/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-45518641/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-712697899/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (583615987/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (149748871/1250000000) := imul_nn (583615987/5000000000) (149748871/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (469077507/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1908036331/10000000000) := imul_nn (469077507/2500000000) (1908036331/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3026257423/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (698250589/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (738344003/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (18677163/156250000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-312905649/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-299640987/5000000000) := imul_px (-312905649/5000000000) (-299640987/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1028115681/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1042506709/5000000000) := imul_nn (1028115681/5000000000) (1042506709/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (19203569/80000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2891970971/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (558915073/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (65607037/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-116724451/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1836960629/10000000000) := imul_px (-116724451/625000000) (-1836960629/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (120136939/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (495262439/5000000000) := imul_nn (120136939/1250000000) (495262439/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (532854909/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (527505171/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3755670877/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (533859591/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-246694157/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-486378279/2500000000) := imul_px (-246694157/1250000000) (-486378279/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-555441663/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-264708441/5000000000) := imul_px (-555441663/10000000000) (-264708441/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1440698347/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-445251387/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1600114607/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1870729923/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-276691223/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-538581273/5000000000) := imul_px (-276691223/2500000000) (-538581273/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-104001289/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1633570923/10000000000) := imul_px (-104001289/625000000) (-1633570923/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2547463239/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-49191633/250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (153620859/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2107888923/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (173924777/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (39242027/2000000000) := imul_nn (173924777/10000000000) (39242027/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1929514599/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1904747941/10000000000) := imul_px (-1929514599/10000000000) (-1904747941/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1186769231/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-354291037/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-393306009/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (101570491/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt60.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (314984291/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (644944643/5000000000) := imul_nn (314984291/2500000000) (644944643/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-697150867/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1364188151/10000000000) := imul_px (-697150867/5000000000) (-1364188151/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-556800649/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-481565899/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1787607743/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1161047169/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (55703517/312500000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1808478301/10000000000) := imul_nn (55703517/312500000) (1808478301/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-191736821/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-359848043/10000000000) := imul_px (-191736821/5000000000) (-359848043/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (334455623/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (663456201/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-434216277/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-380223803/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-305811843/5000000000) (-152856671/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-30316427089/10000000000) (-10616190187/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (1281180891/312500000) (41595000923/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (10069737737/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (20056907207/10000000000) := iadd (10069737737/10000000000) (20056907207/10000000000) (iadd (-1237122031/400000000) (-5384523429/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9338301481/10000000000) (741146663/400000000) hT hS23 (by norm_num)
  have f2 := imul_nx (695096639/10000000000) (500366413/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-4409946883/5000000000) (-8276504989/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (4153518411/2500000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (13326731851/5000000000) := isub (4153518411/2500000000) (13326731851/5000000000) (isub (1667513731/2000000000) (1114598121/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-833595467/10000000000) (-3182281/39062500) hM hr23 (by norm_num)
  have u2 := imul_px (-5354728197/10000000000) (-502364033/1000000000) hT hi23 (by norm_num)
  have hY := iadd (-386770229/625000000) (-2919152133/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6221168963/2500000000) (12626565023/5000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (822309/50000000) (88378691/5000000000) hM hi23 (by norm_num)
  have hYI := isub (2470791847/1000000000) (12544334123/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1952364523561/10000000000) (-975702553987/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1363325119/1250000000) (12000093461/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-353080887651/10000000000) (-173920204169/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-92034391/2000000000) (-3924719/100000000) hwi hi23 (by norm_num)
  have hZ := iadd (-176770529803/5000000000) (-174116440119/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (19441153/100000000) (135636929/625000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (1755523273/250000000) (74868033437/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-72923918137/10000000000) (-8506342507/1250000000) g3 g4 (by norm_num)
  have hPR2 : (11707944001/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (4377871141/2000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1902761213/5000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (2810588763/2000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11707944001/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1902761213/5000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (69/128) (139/256) (114391/8192) (3095023/16777216) (11707944001/10000000000) (1902761213/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3330554719/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-829853911/1250000000) := imul_px (-3330554719/5000000000) (-829853911/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-174670859/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1725669009/10000000000) := imul_px (-174670859/1000000000) (-1725669009/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1669445281/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (420146089/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-174670859/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1725669009/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5170119397/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5140107233/10000000000) := imul_px (-5170119397/10000000000) (-5140107233/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1956701803/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (198576523/1000000000) := imul_nn (1956701803/10000000000) (198576523/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-366245767/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1778938521/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (209993213/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (260096221/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2052019267/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2068817051/5000000000) := imul_nn (2052019267/5000000000) (2068817051/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (11463763/50000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (290671279/1250000000) := imul_nn (11463763/50000000) (290671279/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2272809699/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2358695581/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2502745813/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2585466453/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3719956201/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-921498631/2500000000) := imul_px (-3719956201/10000000000) (-921498631/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-492346697/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-193687839/1000000000) := imul_px (-492346697/2500000000) (-193687839/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-723573251/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1327298943/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (21334361/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (648588063/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (751128413/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3784703677/10000000000) := imul_nn (751128413/2000000000) (3784703677/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-431147267/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-202141267/5000000000) := imul_px (-431147267/10000000000) (-202141267/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2308495563/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1228702367/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (51105879/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (244305529/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-160229827/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1569150191/10000000000) := imul_px (-160229827/1000000000) (-1569150191/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (618295189/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (156294037/500000000) := imul_nn (618295189/2000000000) (156294037/500000000) hp7 hs7 (by norm_num)
  have hS7 : (706197293/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (888254543/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3193687703/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3370186269/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2357248361/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2321715269/10000000000) := imul_px (-2357248361/10000000000) (-2321715269/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1134359551/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-279157043/1250000000) := imul_px (-1134359551/5000000000) (-279157043/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-412762767/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-716730363/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (924968601/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (45477197/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2250634903/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (457069183/2000000000) := imul_nn (2250634903/10000000000) (457069183/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1025368539/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2016284613/10000000000) := imul_px (-1025368539/5000000000) (-2016284613/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (119916767/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (851885189/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1125768477/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-13739917/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt74.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (105311259/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2140648963/10000000000) := imul_nn (105311259/500000000) (2140648963/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (384919993/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (489705049/2500000000) := imul_nn (384919993/2000000000) (489705049/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (541161803/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (374066769/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6240871/78125000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (269866377/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-53141241/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-81032831/625000000) := imul_px (-53141241/400000000) (-81032831/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1190142647/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (37711659/156250000) := imul_nn (1190142647/5000000000) (37711659/156250000) hp11 hs11 (by norm_num)
  have hS11 : (137727799/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (212001107/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1589558391/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (873252921/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt76.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt76.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt76.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt76.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2593823011/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1282776177/5000000000) := imul_px (-2593823011/10000000000) (-1282776177/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-97406493/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-182012507/5000000000) := imul_px (-97406493/2500000000) (-182012507/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1216545021/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-434771749/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (278949081/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (312898667/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt77.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt77.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt77.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt77.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-770250997/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-29666089/400000000) := imul_px (-770250997/10000000000) (-29666089/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-2394667041/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1182062343/5000000000) := imul_px (-2394667041/10000000000) (-1182062343/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-993398009/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1611195723/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (394823769/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (23901937/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt78.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt78.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (789020821/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1610438107/10000000000) := imul_nn (789020821/5000000000) (1610438107/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1808326257/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1775648571/10000000000) := imul_px (-1808326257/10000000000) (-1775648571/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-51094297/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-47351/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-176687811/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1010786587/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt79.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt79.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt79.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt79.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2280481183/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2307384221/10000000000) := imul_nn (2280481183/10000000000) (2307384221/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (66164181/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (289203179/10000000000) := imul_nn (66164181/2500000000) (289203179/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1871726807/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (461325321/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-287211441/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-45098963/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt80.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt80.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt80.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt80.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1150558291/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1181314253/10000000000) := imul_nn (1150558291/10000000000) (1181314253/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (75465143/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1918357813/10000000000) := imul_nn (75465143/400000000) (1918357813/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1511142549/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1743970429/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (737782811/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (239354881/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt81.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt81.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt81.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt81.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-322598871/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-309131301/5000000000) := imul_px (-322598871/5000000000) (-309131301/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (256295341/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2079340243/10000000000) := imul_nn (256295341/1250000000) (2079340243/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (594271839/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (179354891/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2788145539/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (409514331/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt82.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt82.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt82.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt82.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1876388763/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1846107071/10000000000) := imul_px (-1876388763/10000000000) (-1846107071/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (472095911/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (972975319/10000000000) := imul_nn (472095911/5000000000) (972975319/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (500698593/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (204714237/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3732337361/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4249089967/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt83.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt83.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt83.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt83.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1968528957/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-388061247/2000000000) := imul_px (-1968528957/10000000000) (-388061247/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-35861061/625000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-109478663/2000000000) := imul_px (-35861061/625000000) (-109478663/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-366957591/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18334701/200000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (631712077/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (925424163/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt84.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt84.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt84.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt84.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1089880119/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1060122253/10000000000) := imul_px (-1089880119/10000000000) (-1060122253/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-335037323/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-6578493/40000000) := imul_px (-335037323/2000000000) (-6578493/40000000) hp20 hs20 (by norm_num)
  have hS20 : (-2557710483/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1976857303/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (148337377/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1028536701/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt85.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt85.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt85.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt85.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (193863977/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (215562181/10000000000) := imul_nn (193863977/10000000000) (215562181/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1927565423/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-951352133/5000000000) := imul_px (-1927565423/10000000000) (-951352133/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1181923253/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-880647561/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-444191653/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (9648071/625000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt86.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt86.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt86.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt86.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1273904817/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1304071371/10000000000) := imul_nn (1273904817/10000000000) (1304071371/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-690619407/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1350963191/10000000000) := imul_px (-690619407/5000000000) (-1350963191/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1089941689/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-457223751/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1825430467/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-239318811/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt87.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt87.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt87.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt87.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (893165909/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (453022519/2500000000) := imul_nn (893165909/5000000000) (453022519/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-364805539/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-341654909/10000000000) := imul_px (-364805539/10000000000) (-341654909/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (696390129/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (54194653/400000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1095118003/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-384562241/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-624508697/10000000000) (-318272051/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-3059111613/1000000000) (-1073985823/500000000) hT hI23 (by norm_num)
  have e3 := icmul (20542815907/5000000000) (10419517937/2500000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (9870006987/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (19880083237/10000000000) := iadd (9870006987/10000000000) (19880083237/10000000000) (iadd (-31215624827/10000000000) (-21797988511/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9724214263/10000000000) (4730868383/2500000000) hT hS23 (by norm_num)
  have f2 := imul_nx (351513923/5000000000) (100956191/1000000000) hM hI23 (by norm_num)
  have f3 := icmul (-8390527397/10000000000) (-7858062907/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (828635763/500000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (26610973083/10000000000) := isub (828635763/500000000) (26610973083/10000000000) (isub (8714652353/10000000000) (9110222843/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-83526027/1000000000) (-816409463/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-2547626963/5000000000) (-4770782067/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-1482628549/2500000000) (-558719153/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24943882201/10000000000) (790923013/312500000) hT hr23 (by norm_num)
  have v2 := imul_nx (15614697/1000000000) (84076277/5000000000) hM hi23 (by norm_num)
  have hYI := isub (24775729647/10000000000) (12576694723/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-390657018781/2000000000) (-1952325461059/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (170455873/156250000) (12002925873/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-353952853427/10000000000) (-174375054509/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-87574677/2000000000) (-93179337/2500000000) hwi hi23 (by norm_num)
  have hZ := iadd (-88597681703/2500000000) (-174561413183/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (487185199/2500000000) (1087519143/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (66702157773/10000000000) (71256922151/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-13861636271/2000000000) (-64527119487/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11379578379/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (21580402559/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3744903937/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (13989314349/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11379578379/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3744903937/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (69/128) (139/256) (57209/4096) (3095023/16777216) (11379578379/10000000000) (3744903937/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6647270587/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3312561437/5000000000) := imul_px (-6647270587/10000000000) (-3312561437/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-43142251/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-852452623/5000000000) := imul_px (-43142251/250000000) (-852452623/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3352729413/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1687438563/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-43142251/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-852452623/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp90 rp91 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5140128849/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2555267507/5000000000) := imul_px (-5140128849/10000000000) (-2555267507/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1968765289/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1996889379/10000000000) := imul_nn (1968765289/10000000000) (1996889379/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-446849859/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-54239309/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (243075249/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (291984133/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1023258369/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (515807327/1250000000) := imul_nn (1023258369/2500000000) (515807327/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (565078631/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (573197099/2500000000) := imul_nn (565078631/2500000000) (573197099/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (57640851/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (298850091/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2503389773/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2584772529/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp94 rp95 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3706865809/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1836706439/5000000000) := imul_px (-3706865809/10000000000) (-1836706439/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-968487387/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-238152971/1250000000) := imul_px (-968487387/5000000000) (-238152971/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1401231769/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-25652243/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (566414999/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (679548761/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3726913319/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (375585331/1000000000) := imul_nn (3726913319/10000000000) (375585331/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-449966671/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-423494153/10000000000) := imul_px (-449966671/10000000000) (-423494153/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (46513631/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (61831029/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (14556041/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (16003413/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp98 rp99 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1570305029/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1537897517/10000000000) := imul_px (-1570305029/10000000000) (-1537897517/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1539062117/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1556002897/5000000000) := imul_nn (1539062117/5000000000) (1556002897/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (755376521/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (935343643/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1597286281/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1684030201/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp100 rp101 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2354468193/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-72475741/312500000) := imul_px (-2354468193/10000000000) (-72475741/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-223329569/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-68692123/312500000) := imul_px (-223329569/1000000000) (-68692123/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-199886459/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1383880069/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (120159609/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (584956233/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2216409813/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (225115377/1000000000) := imul_nn (2216409813/10000000000) (225115377/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-128114037/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2015269573/10000000000) := imul_px (-128114037/625000000) (-2015269573/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (617318141/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (867273701/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-27213693/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-845357107/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp104 rp105 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2102446529/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (534084351/2500000000) := imul_nn (2102446529/10000000000) (534084351/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (945505107/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1924638703/10000000000) := imul_nn (945505107/5000000000) (1924638703/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (271976467/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (600722221/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (401231247/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (269820399/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1297725987/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-632838689/5000000000) := imul_px (-1297725987/10000000000) (-632838689/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2368091443/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2401217351/10000000000) := imul_nn (2368091443/10000000000) (2401217351/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1422038683/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1737933727/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3170553937/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3480498947/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-257155899/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-635912733/2500000000) := imul_px (-257155899/1000000000) (-635912733/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-18299793/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-340436369/10000000000) := imul_px (-18299793/500000000) (-340436369/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1149520307/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-161143441/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2804558077/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1570031289/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp110 rp111 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-783242319/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-754937033/10000000000) := imul_px (-783242319/10000000000) (-754937033/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1182079111/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-116692803/500000000) := imul_px (-1182079111/5000000000) (-116692803/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-966381313/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-780327119/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (88079971/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (403103259/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (96629041/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (789209131/5000000000) := imul_nn (96629041/625000000) (789209131/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-901862173/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-442772909/2500000000) := imul_px (-901862173/5000000000) (-442772909/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-38669797/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2220503/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1363324491/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-482442559/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp114 rp115 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (882441/3906250) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2285428059/10000000000) := imul_nn (882441/3906250) (2285428059/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (241200509/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (132345147/5000000000) := imul_nn (241200509/10000000000) (132345147/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (187235099/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2303192083/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-561061991/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-87524353/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp116 rp117 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1154658443/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1185086349/10000000000) := imul_nn (1154658443/10000000000) (1185086349/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1856098243/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (943741593/5000000000) := imul_nn (1856098243/10000000000) (943741593/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3027009433/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (109008701/312500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (733974261/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (593644181/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp118 rp119 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-77365437/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-59268627/1000000000) := imul_px (-77365437/1250000000) (-59268627/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (2033600459/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2062065349/10000000000) := imul_nn (2033600459/10000000000) (2062065349/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2408085937/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1447796081/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8648671/31250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3249353711/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp120 rp121 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-923311997/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1816337151/10000000000) := imul_px (-923311997/5000000000) (-1816337151/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (475152667/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1567047/16000000) := imul_nn (475152667/5000000000) (1567047/16000000) hp18 hs18 (by norm_num)
  have hS18 : (561461943/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1079255011/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1858940027/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2114379043/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp122 rp123 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1950983891/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1923264569/10000000000) := imul_px (-1950983891/10000000000) (-1923264569/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-274544843/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-523362563/10000000000) := imul_px (-274544843/5000000000) (-523362563/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-347380487/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-422004779/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (99024699/312500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3705395523/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp124 rp125 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1093888831/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-13307887/125000000) := imul_px (-1093888831/10000000000) (-13307887/125000000) hp20 hc20 (by norm_num)
  have hi20 : (-164466147/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-322913229/2000000000) := imul_px (-164466147/1000000000) (-322913229/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2483410779/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-954320259/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (762064449/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1045414689/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp126 rp127 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (85934293/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (193890503/10000000000) := imul_nn (85934293/5000000000) (193890503/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-476675881/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-5881967/31250000) := imul_px (-476675881/2500000000) (-5881967/31250000) hp21 hs21 (by norm_num)
  have hS21 : (-2311542193/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-342950003/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-191287313/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (104299969/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp128 rp129 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt60.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (622407827/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1274408573/10000000000) := imul_nn (622407827/5000000000) (1274408573/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1377567907/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-673907721/5000000000) := imul_px (-1377567907/10000000000) (-673907721/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1066726539/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-220170721/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1760142533/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-71200969/625000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp130 rp131 h1 h2
  have hx23r : (44823457563801668873/1024000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (358672318854454006377/8192000000000000000) := imul_nn (44823457563801668873/1024000000000000000) (358672318854454006377/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (99513/16384) (99687/16384) hx23r (by norm_num)
  have hd23 := dtrig _ (6225/1024) (87/16384) (by norm_num) hx23
  have hc23r : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2450808207/2500000000) := cos_encl2 _ (6225/1024) (isub (391262839/400000000) (2450808207/2500000000) (imul_nn (1224041609/1250000000) (9792470931/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-10761897/10000000000) (10761897/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-987336439/5000000000) := sin_encl2 _ (6225/1024) (iadd (-2078698643/10000000000) (-987336439/5000000000) (imul_py (-126668753/625000000) (-2026671473/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-10399719/2000000000) (10399719/2000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (391262839/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2450808207/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2078698643/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-987336439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1760813443/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (55826967/312500000) := imul_nn (1760813443/10000000000) (55826967/312500000) hp23 hc23 (by norm_num)
  have hi23 : (-189402729/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-44433437/1250000000) := imul_px (-189402729/5000000000) (-44433437/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (86760863/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (673060751/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2138947991/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1494683/10000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-615219593/10000000000) (-9828379/312500000) hM hS23 (by norm_num)
  have e2 := imul_px (-14933862283/5000000000) (-20866446119/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (40498709189/10000000000) (1284020241/312500000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1001576503/1000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (3981538693/2000000000) := iadd (1001576503/1000000000) (3981538693/2000000000) (iadd (-30482944159/10000000000) (-21180954247/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (605610311/625000000) (18796897551/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (338639117/5000000000) (39102643/400000000) hM hI23 (by norm_num)
  have f3 := icmul (-4356262767/5000000000) (-1021969051/1250000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (16887951309/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (26832144851/10000000000) := isub (16887951309/10000000000) (26832144851/10000000000) (isub (8712198901/10000000000) (18119619317/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-816469393/10000000000) (-797868591/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1057908573/2000000000) (-2481242963/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-3053006129/5000000000) (-5760354517/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12290873327/5000000000) (6236428303/2500000000) hT hr23 (by norm_num)
  have v2 := imul_nx (161071209/10000000000) (43281483/2500000000) hM hi23 (by norm_num)
  have hYI := isub (12204310361/5000000000) (24784642003/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1952361166627/10000000000) (-762266309/3906250) hm hsq (by norm_num)
  have hwi := imul_nn (11997261047/10000000000) (1636376381/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-348782087749/10000000000) (-42950680449/1250000000) hw hr23 (by norm_num)
  have g2 := imul_px (-123973661/2500000000) (-213231817/5000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-349277982393/10000000000) (-172015953613/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2112493853/10000000000) (1169330307/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (69365989413/10000000000) (73956506591/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-35922006369/5000000000) (-67027328799/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11630442351/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (21714207177/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4235325913/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (287699637/200000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11630442351/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4235325913/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (139/256) (35/64) (114391/8192) (1528673/8388608) (11630442351/10000000000) (4235325913/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3321549309/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3310439941/5000000000) := imul_px (-3321549309/5000000000) (-3310439941/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-348397141/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-860501399/5000000000) := imul_px (-348397141/2000000000) (-860501399/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1678450691/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1689560059/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-348397141/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-860501399/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp90 rp91 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5147980147/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1023619169/2000000000) := imul_px (-5147980147/10000000000) (-1023619169/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (389664531/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1977261877/10000000000) := imul_nn (389664531/2000000000) (1977261877/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-358215753/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1738975727/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4126739/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (256259079/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (816374821/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4115288651/10000000000) := imul_nn (816374821/2000000000) (4115288651/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (71261571/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2312811981/10000000000) := imul_nn (71261571/312500000) (2312811981/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (114539767/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (594078231/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1243353611/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (128453553/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp94 rp95 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3696642789/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3662893549/10000000000) := imul_px (-3696642789/10000000000) (-3662893549/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-391408881/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-240592441/1250000000) := imul_px (-391408881/2000000000) (-240592441/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1405847449/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-2058529/16000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (529662817/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (161082883/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (372944799/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3758306729/10000000000) := imul_nn (372944799/1000000000) (3758306729/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-42814017/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-100365707/2500000000) := imul_px (-42814017/1000000000) (-100365707/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2323600541/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (308965763/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (101522647/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7589647/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp98 rp99 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1590165129/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-31145361/200000000) := imul_px (-1590165129/10000000000) (-31145361/200000000) hp7 hc7 (by norm_num)
  have hi7 : (3068066233/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3102210519/10000000000) := imul_nn (3068066233/10000000000) (3102210519/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (183358853/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (457229027/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (39619861/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3345079223/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp100 rp101 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1169089157/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2302932699/10000000000) := imul_px (-1169089157/5000000000) (-2302932699/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2250365253/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2215189403/10000000000) := imul_px (-2250365253/10000000000) (-2215189403/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-802371451/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-277694929/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (919223627/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (56494491/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2231400503/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (90632593/400000000) := imul_nn (2231400503/10000000000) (90632593/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-2033211009/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1999053019/10000000000) := imul_px (-2033211009/10000000000) (-1999053019/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (626657601/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (43867009/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-556993691/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-869163199/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp104 rp105 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt74.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1043682729/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (265185171/1250000000) := imul_nn (1043682729/5000000000) (265185171/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (953683283/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (388256143/2000000000) := imul_nn (953683283/5000000000) (388256143/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2714023059/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (749705387/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (49586199/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (268029379/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-658072531/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-256887521/2000000000) := imul_px (-658072531/5000000000) (-256887521/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2358093553/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (29888057/125000000) := imul_nn (2358093553/10000000000) (29888057/125000000) hp11 hs11 (by norm_num)
  have hS11 : (1397877997/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1714383943/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3151472737/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (865790519/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt76.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt76.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt76.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt76.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-160547961/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-254076971/1000000000) := imul_px (-160547961/625000000) (-254076971/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-385862289/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-45063577/1250000000) := imul_px (-385862289/10000000000) (-45063577/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1170889379/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-826385767/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (172850653/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (155132673/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp110 rp111 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt77.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt77.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt77.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt77.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-190643043/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-734258433/10000000000) := imul_px (-190643043/2500000000) (-734258433/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-474158801/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-292569487/1250000000) := imul_px (-474158801/2000000000) (-292569487/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1933461551/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-7803221/50000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (394816443/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (190524391/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt78.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt78.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (3904643/25000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (796960801/5000000000) := imul_nn (3904643/25000000) (796960801/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1789780229/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-878718733/5000000000) := imul_px (-1789780229/10000000000) (-878718733/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-371604351/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (16638701/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-697481893/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-497669951/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp114 rp115 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt79.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt79.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt79.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt79.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1128242389/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2283104461/10000000000) := imul_nn (1128242389/5000000000) (2283104461/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (261871869/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (3577/125000) := imul_nn (261871869/10000000000) (3577/125000) hp15 hs15 (by norm_num)
  have hS15 : (1884880427/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2316381863/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1133091917/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-354589951/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp116 rp117 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt80.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt80.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt80.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt80.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (113816437/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (584294637/5000000000) := imul_nn (113816437/1000000000) (584294637/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1866305637/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (948846743/5000000000) := imul_nn (1866305637/10000000000) (948846743/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (3023044797/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3484971137/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18330343/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (74282099/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp118 rp119 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt81.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt81.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt81.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt81.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-638096569/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-611457997/10000000000) := imul_px (-638096569/10000000000) (-611457997/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (405559283/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (411290923/2000000000) := imul_nn (405559283/2000000000) (411290923/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (596237057/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (143675657/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (552202027/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3244968199/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp120 rp121 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt82.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt82.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt82.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt82.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-463830693/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-912690453/5000000000) := imul_px (-463830693/2500000000) (-912690453/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (933591421/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (481025921/5000000000) := imul_nn (933591421/10000000000) (481025921/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (33101591/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (524066117/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (923650389/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4207020041/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp122 rp123 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt83.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt83.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt83.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt83.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-38920341/200000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1918117233/10000000000) := imul_px (-38920341/200000000) (-1918117233/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-283607659/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-541133421/10000000000) := imul_px (-283607659/5000000000) (-541133421/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-708195797/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-869984999/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1563693119/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (183294331/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp124 rp125 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt84.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt84.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt84.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt84.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-538600247/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-65486807/625000000) := imul_px (-538600247/5000000000) (-65486807/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-1655697557/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1625489891/10000000000) := imul_px (-1655697557/10000000000) (-1625489891/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-311699011/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1917773911/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1471688681/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2040396729/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp126 rp127 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt85.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt85.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt85.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt85.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (191572059/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (42602753/2000000000) := imul_nn (191572059/10000000000) (42602753/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-119048587/625000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-940104963/5000000000) := imul_px (-119048587/625000000) (-940104963/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2302020029/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-852380073/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-433088711/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (160186803/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp128 rp129 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt86.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt86.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt86.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt86.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (125861567/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1288420451/10000000000) := imul_nn (125861567/1000000000) (1288420451/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1364661763/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-266949841/2000000000) := imul_px (-1364661763/10000000000) (-266949841/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1043404359/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-83267939/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-898875237/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-587281201/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp130 rp131 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt87.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt87.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt87.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt87.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1764586223/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1790030751/10000000000) := imul_nn (1764586223/10000000000) (1790030751/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-36036461/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-337495833/10000000000) := imul_px (-36036461/1000000000) (-337495833/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (90147733/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (85855691/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-539528771/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-302411647/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-627819741/10000000000) (-81696383/2500000000) hM hS23 (by norm_num)
  have e2 := imul_px (-6028496379/2000000000) (-4222799159/2000000000) hT hI23 (by norm_num)
  have e3 := icmul (40585483129/10000000000) (41170707273/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (9815181493/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (9864962973/5000000000) := iadd (9815181493/10000000000) (9864962973/5000000000) (iadd (-7692575409/2500000000) (-21440781327/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2517599933/2500000000) (9593199661/5000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (685151387/10000000000) (197265207/2000000000) hM hI23 (by norm_num)
  have f3 := icmul (-828838603/1000000000) (-7762404159/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (526452433/312500000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (5357926793/2000000000) := isub (526452433/312500000) (5357926793/2000000000) (isub (9084073697/10000000000) (3700249587/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-102262499/1250000000) (-199894533/2500000000) hM hr23 (by norm_num)
  have u2 := imul_px (-5033227289/10000000000) (-471270579/1000000000) hT hi23 (by norm_num)
  have hY := iadd (-5851327281/10000000000) (-2756141961/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4928046451/2000000000) (25001432919/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (152927799/10000000000) (164697889/10000000000) hM hi23 (by norm_num)
  have hYI := isub (12237767183/5000000000) (155303157/62500000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1953281736971/10000000000) (-15618576833/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (600004673/500000000) (13094100953/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-69928687491/2000000000) (-344504068779/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-471865059/10000000000) (-404998153/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-175057651257/5000000000) (-86227266733/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2117519959/10000000000) (2343884337/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (65890057481/10000000000) (70389361137/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-34135920589/5000000000) (-7943271643/1250000000) g3 g4 (by norm_num)
  have hPR2 : (11302789749/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (4281183811/2000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (65232243/156250000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (572865081/400000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11302789749/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (65232243/156250000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (139/256) (35/64) (57209/4096) (1528673/8388608) (11302789749/10000000000) (65232243/156250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (114445/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (114445/8192) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7932722907928464713/819200000000000000) := imul_nn (19827128526300315963/2048000000000000000) (7932722907928464713/819200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3565997/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3481/1024) (1453/1048576) (by norm_num) hx2
  have hc2r : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832967569/5000000000) := cos_encl2 _ (3481/1024) (isub (-9673010733/10000000000) (-4832967569/5000000000) (imul_py (-4834738789/5000000000) (-9669468293/10000000000) pt132.1 hd2.1 (by norm_num)) (imul_nx (-706631/2000000000) (706631/2000000000) pt132.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2536344413/10000000000) := sin_encl2 _ (3481/1024) (iadd (-640786159/2500000000) (-2536344413/10000000000) (imul_py (-2549745749/10000000000) (-25497433/100000000) pt132.2 hd2.1 (by norm_num)) (imul_nx (-13398887/10000000000) (13398887/10000000000) pt132.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4832967569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2536344413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6657141231/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6634281873/10000000000) := imul_px (-6657141231/10000000000) (-6634281873/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-70560103/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-348167529/2000000000) := imul_px (-70560103/400000000) (-348167529/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3342858769/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3365718127/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-70560103/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-348167529/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25146136675344718111/1638400000000000000) := imul_nn (31425255211180293101/2048000000000000000) (25146136675344718111/1638400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (22757/8192) (22787/8192) hx3r (by norm_num)
  have hd3 := dtrig _ (5693/2048) (15/8192) (by norm_num) hx3
  have hc3r : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346088627/10000000000) := cos_encl2 _ (5693/2048) (isub (-9359066903/10000000000) (-9346088627/10000000000) (imul_py (-1870517121/2000000000) (-374102797/400000000) pt133.1 hd3.1 (by norm_num)) (imul_px (-3240649/5000000000) (3240649/5000000000) pt133.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (444597247/1250000000) := sin_encl2 _ (5693/2048) (iadd (3522521849/10000000000) (444597247/1250000000) (imul_nn (707929389/2000000000) (44245661/125000000) pt133.2 hd3.1 (by norm_num)) (imul_nx (-2140637/1250000000) (2140637/1250000000) pt133.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9346088627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444597247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-517647917/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5147162383/10000000000) := imul_px (-517647917/1000000000) (-5147162383/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1939955063/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1967246019/10000000000) := imul_nn (1939955063/10000000000) (1967246019/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1833620401/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-55670133/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (21994061/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (113204187/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586544581584676671/81920000000000000) := imul_nn (39654257052627234111/2048000000000000000) (1586544581584676671/81920000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537737/1048576) (542583/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1055/2048) (2423/1048576) (by norm_num) hx4
  have hc4r : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1089204721/1250000000) := cos_encl2 _ (1055/2048) (isub (8690846507/10000000000) (1089204721/1250000000) (imul_nn (217555763/250000000) (1740450751/2000000000) pt134.1 hd4.1 (by norm_num)) (imul_px (-11384013/10000000000) (11384013/10000000000) pt134.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (309165441/625000000) := sin_encl2 _ (1055/2048) (iadd (2453208193/5000000000) (309165441/625000000) (imul_nn (615815643/1250000000) (2463269149/5000000000) pt134.2 hd4.1 (by norm_num)) (imul_px (-10054379/5000000000) (10054379/5000000000) pt134.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089204721/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (309165441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (40941353/100000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (825432689/2000000000) := imul_nn (40941353/100000000) (825432689/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (288917951/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1171475189/5000000000) := imul_nn (288917951/1250000000) (1171475189/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2260514899/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2345719189/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (77728003/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (80292461/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3683842437772448611/163840000000000000) := imul_nn (92074333532389050903/4096000000000000000) (3683842437772448611/163840000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3805835/1048576) (3811701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7439/2048) (2933/1048576) (by norm_num) hx5
  have hc5r : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8806666731/10000000000) := cos_encl2 _ (7439/2048) (isub (-4416532673/5000000000) (-8806666731/10000000000) (imul_py (-8819883291/10000000000) (-4409924393/5000000000) pt135.1 hd5.1 (by norm_num)) (imul_nx (-2636411/2000000000) (2636411/2000000000) pt135.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4688023693/10000000000) := sin_encl2 _ (7439/2048) (iadd (-2368691397/5000000000) (-4688023693/10000000000) (imul_py (-2356356231/5000000000) (-188507761/400000000) pt135.2 hd5.1 (by norm_num)) (imul_nx (-6167583/2500000000) (6167583/2500000000) pt135.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8806666731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4688023693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3709565907/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3675298009/10000000000) := imul_px (-3709565907/10000000000) (-3675298009/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-79581133/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1222787/6250000) := imul_px (-79581133/400000000) (-1222787/6250000) hp5 hs5 (by norm_num)
  have hS5 : (-11320711/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-66478941/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (497767771/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19153111/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8202316498236264421/327680000000000000) := imul_nn (102504767475014365289/4096000000000000000) (8202316498236264421/327680000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3241347/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12655/2048) (1667/524288) (by norm_num) hx6
  have hc6r : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9949283503/10000000000) := cos_encl2 _ (12655/2048) (isub (9942632557/10000000000) (9949283503/10000000000) (imul_nn (2486483223/2500000000) (155405987/156250000) pt136.1 hd6.1 (by norm_num)) (imul_nx (-660067/2000000000) (660067/2000000000) pt136.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251589719/2500000000) := sin_encl2 _ (12655/2048) (iadd (-106961163/1000000000) (-251589719/2500000000) (imul_py (-1037987877/10000000000) (-1037982629/10000000000) pt136.2 hd6.1 (by norm_num)) (imul_px (-31623753/10000000000) (31623753/10000000000) pt136.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9949283503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251589719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (234892633/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1893606791/5000000000) := imul_nn (234892633/625000000) (1893606791/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-40714969/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-380400317/10000000000) := imul_px (-40714969/1000000000) (-380400317/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (28865389/125000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1228817381/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (90618081/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (46499847/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (11134984350436863339/409600000000000000) := imul_nn (111323573717251968211/4096000000000000000) (11134984350436863339/409600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072621/524288) (1076243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4197/2048) (1811/524288) (by norm_num) hx7
  have hc7r : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286985093/5000000000) := cos_encl2 _ (4197/2048) (isub (-463532211/1000000000) (-2286985093/5000000000) (imul_py (-1151164971/2500000000) (-1151158103/2500000000) pt137.1 hd7.1 (by norm_num)) (imul_px (-15331113/5000000000) (15331113/5000000000) pt137.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2223169733/2500000000) := sin_encl2 _ (4197/2048) (iadd (1107601883/1250000000) (2223169733/2500000000) (imul_nn (8876720519/10000000000) (8876773477/10000000000) pt137.2 hd7.1 (by norm_num)) (imul_nx (-3181091/2000000000) (3181091/2000000000) pt137.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2286985093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2223169733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-811875457/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-397531289/2500000000) := imul_px (-811875457/5000000000) (-397531289/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3080432177/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (623020157/2000000000) := imul_nn (3080432177/10000000000) (623020157/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (342740103/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (433754803/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1585525129/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (167380001/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (47596337447530160303/1638400000000000000) := imul_nn (118962771157908247309/4096000000000000000) (47596337447530160303/1638400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4108531/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8017/2048) (3827/1048576) (by norm_num) hx8
  have hc8r : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132950743/10000000000) := cos_encl2 _ (8017/2048) (isub (-7183967073/10000000000) (-7132950743/10000000000) (imul_py (-7158482747/10000000000) (-7158435069/10000000000) pt138.1 hd8.1 (by norm_num)) (imul_nx (-12742163/5000000000) (12742163/5000000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6956385707/10000000000) := sin_encl2 _ (8017/2048) (iadd (-700868501/1000000000) (-6956385707/10000000000) (imul_py (-1745639653/2500000000) (-1396502421/2000000000) pt138.2 hd8.1 (by norm_num)) (imul_nx (-13063199/5000000000) (13063199/5000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7132950743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6956385707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-234176113/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-461263793/2000000000) := imul_px (-234176113/1000000000) (-461263793/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1142312177/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-140576853/625000000) := imul_px (-1142312177/5000000000) (-140576853/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-414070231/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1438809359/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (55401619/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (274592593/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (50292273350669133679/1638400000000000000) := imul_nn (31425255211193565589/1024000000000000000) (50292273350669133679/1638400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (22757/4096) (22787/4096) hx9r (by norm_num)
  have hd9 := dtrig _ (5693/1024) (15/4096) (by norm_num) hx9
  have hc9r : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7518418257/10000000000) := cos_encl2 _ (5693/1024) (isub (7469874487/10000000000) (7518418257/10000000000) (imul_nn (1498824249/2000000000) (7494171499/10000000000) pt139.1 hd9.1 (by norm_num)) (imul_nx (-12123379/5000000000) (12123379/5000000000) pt139.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3296746219/5000000000) := sin_encl2 _ (5693/1024) (iadd (-6648425789/10000000000) (-3296746219/5000000000) (imul_py (-6620981313/10000000000) (-3310468457/5000000000) pt139.2 hd9.1 (by norm_num)) (imul_px (-6861119/2500000000) (6861119/2500000000) pt139.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7518418257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3296746219/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2265631359/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (143750843/625000000) := imul_nn (2265631359/10000000000) (143750843/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-81354713/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1999822521/10000000000) := imul_px (-81354713/400000000) (-1999822521/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (121870087/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (861204129/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1147441921/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-901452149/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26351935096780567941/819200000000000000) := imul_nn (13172859058504282999/409600000000000000) (26351935096780567941/819200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (390135/524288) (394249/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (383/512) (2057/524288) (by norm_num) hx10
  have hc10r : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1839218847/2500000000) := cos_encl2 _ (383/512) (isub (7303444157/10000000000) (1839218847/2500000000) (imul_nn (7330131563/10000000000) (3665093991/5000000000) pt140.1 hd10.1 (by norm_num)) (imul_px (-13343703/5000000000) (13343703/5000000000) pt140.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707710797/2500000000) := sin_encl2 _ (383/512) (iadd (3386636039/5000000000) (1707710797/2500000000) (imul_nn (212563483/312500000) (680208381/1000000000) pt140.2 hd10.1 (by norm_num)) (imul_px (-14379689/5000000000) (14379689/5000000000) pt140.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1839218847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1707710797/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (522996507/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1063166187/5000000000) := imul_nn (522996507/2500000000) (1063166187/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (970062223/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (987147549/5000000000) := imul_nn (970062223/5000000000) (987147549/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2701336463/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2987536503/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (31707301/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1072842949/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (54885424899102330807/1638400000000000000) := imul_nn (68590595330734200853/2048000000000000000) (54885424899102330807/1638400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1092411/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4259/2048) (2107/524288) (by norm_num) hx11
  have hc11r : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209025677/2500000000) := cos_encl2 _ (4259/2048) (isub (-2453168381/5000000000) (-1209025677/2500000000) (imul_py (-1217809851/2500000000) (-2435600033/5000000000) pt141.1 hd11.1 (by norm_num)) (imul_px (-17548679/5000000000) (17548679/5000000000) pt141.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2188226239/2500000000) := sin_encl2 _ (4259/2048) (iadd (2178420379/2500000000) (2188226239/2500000000) (imul_nn (8733257973/10000000000) (8733328499/10000000000) pt141.2 hd11.1 (by norm_num)) (imul_nx (-19576457/10000000000) (19576457/10000000000) pt141.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1209025677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2188226239/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-673522109/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1315381093/10000000000) := imul_px (-673522109/5000000000) (-1315381093/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (474010277/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (600781733/2500000000) := imul_nn (474010277/2000000000) (600781733/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (270858449/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (167215541/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (316273391/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3475969881/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (56877028307017971877/1638400000000000000) := imul_nn (142159024527668087167/4096000000000000000) (56877028307017971877/1638400000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450633/1048576) (3459319/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1687/512) (4343/1048576) (by norm_num) hx12
  have hc12r : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617266897/625000000) := cos_encl2 _ (1687/512) (isub (-4944503307/5000000000) (-617266897/625000000) (imul_py (-9882680867/10000000000) (-9882596099/10000000000) pt142.1 hd12.1 (by norm_num)) (imul_nx (-6325747/10000000000) (6325747/10000000000) pt142.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92896631/625000000) := sin_encl2 _ (1687/512) (iadd (-392055881/2500000000) (-92896631/625000000) (imul_py (-1527291361/10000000000) (-1527278259/10000000000) pt142.2 hd12.1 (by norm_num)) (imul_nx (-40932163/10000000000) (40932163/10000000000) pt142.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-617266897/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-92896631/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1295319113/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2562306103/10000000000) := imul_px (-1295319113/5000000000) (-2562306103/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-205414961/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-96404653/2500000000) := imul_px (-205414961/5000000000) (-96404653/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1236345981/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-890150693/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (687975997/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3090351269/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5870912584295756027/163840000000000000) := imul_nn (146738187790963408191/4096000000000000000) (5870912584295756027/163840000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4631927/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4519/1024) (4471/1048576) (by norm_num) hx13
  have hc13r : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581554621/2000000000) := cos_encl2 _ (4519/1024) (isub (-1494643109/5000000000) (-581554621/2000000000) (imul_py (-368567883/1250000000) (-2948516259/10000000000) pt143.1 hd13.1 (by norm_num)) (imul_nx (-20371577/5000000000) (20371577/5000000000) pt143.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542763129/10000000000) := sin_encl2 _ (4519/1024) (iadd (-597999653/625000000) (-9542763129/10000000000) (imul_py (-477771111/500000000) (-9555335357/10000000000) pt143.2 hd13.1 (by norm_num)) (imul_nx (-3143057/2500000000) (3143057/2500000000) pt143.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-581554621/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542763129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-750036947/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-144462069/2000000000) := imul_px (-750036947/10000000000) (-144462069/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2400689937/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-296310797/1250000000) := imul_px (-2400689937/10000000000) (-296310797/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-124148933/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-806230519/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (351214051/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (719864893/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7550672902198012891/204800000000000000) := imul_nn (1887222884623820411/51200000000000000) (7550672902198012891/204800000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854163/524288) (2858733/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5579/1024) (2285/524288) (by norm_num) hx14
  have hc14r : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686126167/2500000000) := cos_encl2 _ (5579/1024) (isub (3339914259/5000000000) (1686126167/2500000000) (imul_nn (3356067359/5000000000) (1678049617/2500000000) pt144.1 hd14.1 (by norm_num)) (imul_nx (-161531/50000000) (161531/50000000) pt144.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691629609/5000000000) := sin_encl2 _ (5579/1024) (iadd (-7441837057/10000000000) (-3691629609/5000000000) (imul_py (-3706291669/5000000000) (-7412512937/10000000000) pt144.2 hd14.1 (by norm_num)) (imul_px (-29253719/10000000000) (29253719/10000000000) pt144.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1686126167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3691629609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (199233961/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (203247747/1250000000) := imul_nn (199233961/1250000000) (203247747/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-358819321/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1761717057/10000000000) := imul_px (-358819321/2000000000) (-1761717057/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-9812781/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6760469/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-721441277/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-260463041/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (242127191613472451/6400000000000000) := imul_nn (154924843954802612639/4096000000000000000) (242127191613472451/6400000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (139965/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (33/256) (4797/1048576) (by norm_num) hx15
  have hc15r : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961455867/5000000000) := cos_encl2 _ (33/256) (isub (7928837/8000000) (4961455867/5000000000) (imul_nn (77475993/78125000) (61981443/62500000) pt145.1 hd15.1 (by norm_num)) (imul_px (-2940427/5000000000) (2940427/5000000000) pt145.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1330863637/10000000000) := sin_encl2 _ (33/256) (iadd (6200569/50000000) (1330863637/10000000000) (imul_nn (160685249/1250000000) (257099089/2000000000) pt145.2 hd15.1 (by norm_num)) (imul_px (-354439/78125000) (354439/78125000) pt145.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961455867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1330863637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2277919823/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (57622589/250000000) := imul_nn (2277919823/10000000000) (57622589/250000000) hp15 hc15 (by norm_num)
  have hi15 : (28502337/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (309134297/10000000000) := imul_nn (28502337/1000000000) (309134297/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1885408583/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1159212249/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-72366199/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-732717867/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (15865445815841708241/409600000000000000) := imul_nn (79308514105280955989/2048000000000000000) (15865445815841708241/409600000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (537737/524288) (542583/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1055/1024) (2423/524288) (by norm_num) hx16
  have hc16r : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1296367677/2500000000) := cos_encl2 _ (1055/1024) (isub (5106162499/10000000000) (1296367677/2500000000) (imul_nn (2572894563/5000000000) (5145844081/10000000000) pt146.1 hd16.1 (by norm_num)) (imul_px (-39626627/10000000000) (39626627/10000000000) pt146.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2149544707/2500000000) := sin_encl2 _ (1055/1024) (iadd (8550524163/10000000000) (2149544707/2500000000) (imul_nn (8574305711/10000000000) (53589983/62500000) pt146.2 hd16.1 (by norm_num)) (imul_px (-5945387/2500000000) (5945387/2500000000) pt146.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1296367677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2149544707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1133169389/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1163302121/10000000000) := imul_nn (1133169389/10000000000) (1163302121/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (379509749/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (964452431/5000000000) := imul_nn (379509749/2000000000) (964452431/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (754644493/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3481726619/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (739689561/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (239237399/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (64849420232123213679/1638400000000000000) := imul_nn (40521325550014571171/1024000000000000000) (64849420232123213679/1638400000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (981501/524288) (986627/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (961/512) (2563/524288) (by norm_num) hx17
  have hc17r : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593463137/2000000000) := cos_encl2 _ (961/512) (isub (-61211519/200000000) (-593463137/2000000000) (imul_py (-120558553/400000000) (-301392781/1000000000) pt147.1 hd17.1 (by norm_num)) (imul_px (-372897/80000000) (372897/80000000) pt147.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774861613/5000000000) := sin_encl2 _ (961/512) (iadd (4760070779/5000000000) (4774861613/5000000000) (imul_nn (381395017/400000000) (9534989359/10000000000) pt147.2 hd17.1 (by norm_num)) (imul_nx (-14733867/10000000000) (14733867/10000000000) pt147.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-593463137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774861613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-664529921/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-159297187/2500000000) := imul_px (-664529921/10000000000) (-159297187/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2044314703/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1036745521/5000000000) := imul_nn (2044314703/10000000000) (1036745521/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2354048051/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2844537871/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (348000533/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3269678037/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307885958325290317/81920000000000000) := imul_nn (20669409737178483727/512000000000000000) (3307885958325290317/81920000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400281/524288) (1405479/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (685/256) (2599/524288) (by norm_num) hx18
  have hc18r : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-445609963/500000000) := cos_encl2 _ (685/256) (isub (-1119604919/1250000000) (-445609963/500000000) (imul_py (-2233643549/2500000000) (-279202013/312500000) pt148.1 hd18.1 (by norm_num)) (imul_px (-5566289/2500000000) (5566289/2500000000) pt148.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267884751/5000000000) := sin_encl2 _ (685/256) (iadd (2223566693/5000000000) (2267884751/5000000000) (imul_nn (89828477/200000000) (2245739519/5000000000) pt148.2 hd18.1 (by norm_num)) (imul_nx (-1384077/312500000) (1384077/312500000) pt148.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-445609963/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2267884751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-5892977/31250000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1855285957/10000000000) := imul_px (-5892977/31250000) (-1855285957/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (925776441/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (954950623/10000000000) := imul_nn (925776441/10000000000) (954950623/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (468295411/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (494625957/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (741956141/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (211231433/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (8424407974270144213/204800000000000000) := imul_nn (168448409559079032291/4096000000000000000) (8424407974270144213/204800000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796015/524288) (1801297/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3513/1024) (2641/524288) (by norm_num) hx19
  have hc19r : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2392652219/2500000000) := cos_encl2 _ (3513/1024) (isub (-1199931177/1250000000) (-2392652219/2500000000) (imul_py (-9585089951/10000000000) (-9584968341/10000000000) pt149.1 hd19.1 (by norm_num)) (imul_nx (-2871893/2000000000) (2871893/2000000000) pt149.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2802303637/10000000000) := sin_encl2 _ (3513/1024) (iadd (-2898905901/10000000000) (-2802303637/10000000000) (imul_py (-2850622853/10000000000) (-570117337/2000000000) pt149.2 hd19.1 (by norm_num)) (imul_nx (-6035381/1250000000) (6035381/1250000000) pt149.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2392652219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2802303637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1962992041/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1934710441/10000000000) := imul_px (-1962992041/10000000000) (-1934710441/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-296398729/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-8851393/156250000) := imul_px (-296398729/5000000000) (-8851393/156250000) hp19 hs19 (by norm_num)
  have hS19 : (-149469663/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-945458527/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3116983247/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (914534877/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (68569316009397808543/1638400000000000000) := imul_nn (171382847637696380241/4096000000000000000) (68569316009397808543/1638400000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1088559/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4247/1024) (1327/262144) (by norm_num) hx20
  have hc20r : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5310725913/10000000000) := cos_encl2 _ (4247/1024) (isub (-5396306303/10000000000) (-5310725913/10000000000) (imul_py (-1070710081/2000000000) (-5353481811/10000000000) pt150.1 hd20.1 (by norm_num)) (imul_nx (-21377949/5000000000) (21377949/5000000000) pt150.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1052382851/1250000000) := sin_encl2 _ (4247/1024) (iadd (-8473371479/10000000000) (-1052382851/1250000000) (imul_py (-8446271253/10000000000) (-4223081517/5000000000) pt150.2 hd20.1 (by norm_num)) (imul_nx (-13550113/5000000000) (13550113/5000000000) pt150.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5310725913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1052382851/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-134174661/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-522041403/5000000000) := imul_px (-134174661/1250000000) (-522041403/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1685466587/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1655178381/10000000000) := imul_px (-1685466587/10000000000) (-1655178381/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1284046959/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1989541333/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (71575833/500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2002961127/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (435537962981699753/10240000000000000) := imul_nn (174174084139665415529/4096000000000000000) (435537962981699753/10240000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5069183/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4945/1024) (5503/1048576) (by norm_num) hx21
  have hc21r : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1216601557/10000000000) := cos_encl2 _ (4945/1024) (isub (222467639/2000000000) (1216601557/10000000000) (imul_nn (1164461857/10000000000) (232895579/2000000000) pt151.1 hd21.1 (by norm_num)) (imul_nx (-26061831/5000000000) (26061831/5000000000) pt151.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2481430027/2500000000) := sin_encl2 _ (4945/1024) (iadd (-621129963/625000000) (-2481430027/2500000000) (imul_py (-4965984073/5000000000) (-993183137/1000000000) pt151.2 hd21.1 (by norm_num)) (imul_px (-3055631/5000000000) (3055631/5000000000) pt151.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1216601557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2481430027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (26620903/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (58929109/2500000000) := imul_nn (26620903/1250000000) (58929109/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-962750969/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-950184519/5000000000) := imul_px (-962750969/5000000000) (-950184519/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1177563347/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1753824897/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-246992639/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (102592089/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (70750870714939026357/1638400000000000000) := imul_nn (176835447714121951957/4096000000000000000) (70750870714939026357/1638400000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869549/524288) (2875091/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2805/512) (2771/524288) (by norm_num) hx22
  have hc22r : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6971578699/10000000000) := cos_encl2 _ (2805/512) (isub (6895310469/10000000000) (6971578699/10000000000) (imul_nn (6933396163/10000000000) (1386698601/2000000000) pt152.1 hd22.1 (by norm_num)) (imul_nx (-19042847/5000000000) (19042847/5000000000) pt152.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-896158823/1250000000) := sin_encl2 _ (2805/512) (iadd (-3621330951/5000000000) (-896158823/1250000000) (imul_py (-7206016567/10000000000) (-7205915919/10000000000) pt152.2 hd22.1 (by norm_num)) (imul_px (-7329067/2000000000) (7329067/2000000000) pt152.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6971578699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-896158823/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (321810337/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1317291031/10000000000) := imul_nn (321810337/2500000000) (1317291031/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1368512639/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1338385207/10000000000) := imul_px (-1368512639/10000000000) (-1338385207/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-533942673/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-218266933/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1862497917/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-617896559/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (71768327108422845783/1638400000000000000) := imul_nn (89689244299518368527/2048000000000000000) (71768327108422845783/1638400000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3195227/524288) (3200677/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3123/512) (2725/524288) (by norm_num) hx23
  have hc23r : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9841459967/10000000000) := cos_encl2 _ (3123/512) (isub (4911175677/5000000000) (9841459967/10000000000) (imul_nn (9831839259/10000000000) (4915986031/5000000000) pt153.1 hd23.1 (by norm_num)) (imul_nx (-1897581/2000000000) (1897581/2000000000) pt153.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1774339217/10000000000) := sin_encl2 _ (3123/512) (iadd (-1876567717/10000000000) (-1774339217/10000000000) (imul_py (-456366449/2500000000) (-912720569/5000000000) pt153.2 hd23.1 (by norm_num)) (imul_px (-51101921/10000000000) (51101921/10000000000) pt153.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9841459967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1774339217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1789944023/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1815530357/10000000000) := imul_nn (1789944023/10000000000) (1815530357/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-43273123/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-161670447/5000000000) := imul_px (-43273123/1250000000) (-161670447/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (722058677/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1378996491/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2208682901/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-389783503/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp155 rp156 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (72742474122854667427/1638400000000000000) := imul_nn (181813281580321580209/4096000000000000000) (72742474122854667427/1638400000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (425413/1048576) (436795/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (421/1024) (5691/1048576) (by norm_num) hx24
  have hc24r : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9188377187/10000000000) := cos_encl2 _ (421/1024) (isub (9144861501/10000000000) (9188377187/10000000000) (imul_nn (9166551839/10000000000) (9166686849/10000000000) pt154.1 hd24.1 (by norm_num)) (imul_px (-10845169/5000000000) (10845169/5000000000) pt154.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (809246179/2000000000) := sin_encl2 _ (421/1024) (iadd (3946670203/10000000000) (809246179/2000000000) (imul_nn (1998210559/5000000000) (199823999/500000000) pt154.2 hd24.1 (by norm_num)) (imul_px (-9950183/2000000000) (9950183/2000000000) pt154.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9188377187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (809246179/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1628415211/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (828302617/5000000000) := imul_nn (1628415211/10000000000) (828302617/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (87847391/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (729509373/10000000000) := imul_nn (87847391/1250000000) (729509373/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (73452309/312500000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (121424069/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1505903773/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-829624639/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1399222671/10000000000) (-1074240019/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-21037983069/10000000000) (-144842517/125000000) hT hI24 (by norm_num)
  have e3 := icmul (4885245633/1250000000) (2484907851/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (4161189831/2500000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (27096884237/10000000000) := iadd (4161189831/2500000000) (27096884237/10000000000) (iadd (-1121860287/500000000) (-12661641379/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32829165199/10000000000) (10602094709/2500000000) hT hS24 (by norm_num)
  have f2 := imul_nx (75832877/2000000000) (694127521/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (263542173/156250000) (2188528119/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (7313406363/5000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (25162515379/10000000000) := isub (7313406363/5000000000) (25162515379/10000000000) (isub (16067518839/5000000000) (42029214451/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-190897869/2500000000) (-744236639/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (1963148981/2000000000) (10191491723/10000000000) hT hi24 (by norm_num)
  have hY := iadd (9052153429/10000000000) (2361813771/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11372071021/5000000000) (23143333253/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-336258227/10000000000) (-321192023/10000000000) hM hi24 (by norm_num)
  have hYI := isub (4613066813/2000000000) (586989787/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-488551470377/2500000000) (-1953246031403/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10911750793/10000000000) (6002879143/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-161867384581/5000000000) (-79517388709/2500000000) hw hr24 (by norm_num)
  have g2 := imul_nn (76685507/1000000000) (21895783/250000000) hwi hi24 (by norm_num)
  have hZ := iadd (-80741978523/2500000000) (-79298430879/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (111055381/625000000) (994440101/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-71280575367/5000000000) (-137270054271/10000000000) hw hi24 (by norm_num)
  have hZI := isub (139046940367/10000000000) (18068753867/1250000000) g3 g4 (by norm_num)
  have hPR2 : (10799715413/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (5367360107/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1684909431/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (14131758177/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10799715413/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1684909431/5000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (69/128) (139/256) (114445/8192) (378103/2097152) (10799715413/10000000000) (1684909431/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt157.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt157.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt157.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt157.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6653449497/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3315551781/5000000000) := imul_px (-6653449497/10000000000) (-3315551781/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1775977029/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1754813881/10000000000) := imul_px (-1775977029/10000000000) (-1754813881/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3346550503/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1684448219/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1775977029/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1754813881/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt158.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt158.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt158.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt158.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5183502251/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-103068661/200000000) := imul_px (-5183502251/10000000000) (-103068661/200000000) hp3 hc3 (by norm_num)
  have hi3 : (384255627/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1950618161/10000000000) := imul_nn (384255627/2000000000) (1950618161/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-459237937/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-446134153/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (72650553/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4895107/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt159.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4083445383/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4117321559/10000000000) := imul_nn (4083445383/10000000000) (4117321559/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (582161381/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (5904337/25000000) := imul_nn (582161381/2500000000) (5904337/25000000) hp4 hs4 (by norm_num)
  have hS4 : (449298727/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2332784947/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (247394663/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (63938477/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt160.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt160.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt160.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt160.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-924767813/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-229030801/625000000) := imul_px (-924767813/2500000000) (-229030801/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-2009611047/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-987992481/5000000000) := imul_px (-2009611047/10000000000) (-987992481/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1452577617/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1331707869/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (464335583/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (290777059/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt161.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt161.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt161.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt161.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (752120817/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3789376063/10000000000) := imul_nn (752120817/2000000000) (3789376063/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-76958687/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-358530363/10000000000) := imul_px (-76958687/2000000000) (-358530363/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (577006617/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1228834097/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19885537/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (44604751/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1643216983/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1609919473/10000000000) := imul_px (-1643216983/10000000000) (-1609919473/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (95945269/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (776190001/2500000000) := imul_nn (95945269/312500000) (776190001/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (132961897/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (847748721/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (787447689/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3327783759/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt163.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt163.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt163.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt163.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2326166077/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1145406641/5000000000) := imul_px (-2326166077/10000000000) (-1145406641/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-115021281/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2265095087/10000000000) := imul_px (-115021281/500000000) (-2265095087/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-103834787/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1443064561/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (53085321/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (33209021/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt164.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt164.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt164.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt164.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2280320457/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2314744329/10000000000) := imul_nn (2280320457/10000000000) (2314744329/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-50427457/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1983045439/10000000000) := imul_px (-50427457/250000000) (-1983045439/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (123792773/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (108959971/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-145966643/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-920356767/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt165.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2076681559/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1055463981/5000000000) := imul_nn (2076681559/10000000000) (1055463981/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1956576037/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (248834749/1250000000) := imul_nn (1956576037/10000000000) (248834749/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (168477839/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (298260773/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (788842893/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (42812849/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt166.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt166.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt166.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt166.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1365615963/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-266803369/2000000000) := imul_px (-1365615963/10000000000) (-266803369/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2359597457/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2392636509/10000000000) := imul_nn (2359597457/10000000000) (2392636509/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1330029461/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (329718177/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (62968807/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1731478867/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt167.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt167.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt167.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt167.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-646832221/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1279414191/5000000000) := imul_px (-646832221/2500000000) (-1279414191/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-86473261/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-203414081/5000000000) := imul_px (-86473261/2000000000) (-203414081/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1257299423/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-910237497/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (543214809/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (764032393/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt168.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt168.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt168.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt168.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-365176933/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-702341081/10000000000) := imul_px (-365176933/5000000000) (-702341081/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2406728561/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2376502901/10000000000) := imul_px (-2406728561/10000000000) (-2376502901/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1987653289/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-806289289/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (77336371/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (679626671/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt169.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1609270301/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (328342103/2000000000) := imul_nn (1609270301/10000000000) (328342103/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-17800091/100000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-873685123/5000000000) := imul_px (-17800091/100000000) (-873685123/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-94595747/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (29131937/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-22979119/156250000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-42709743/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt170.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt170.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (568791933/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (575564773/2500000000) := imul_nn (568791933/2500000000) (575564773/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (152613049/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2633479/80000000) := imul_nn (152613049/5000000000) (2633479/80000000) hp15 hs15 (by norm_num)
  have hS15 : (237098093/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2331391029/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-582718759/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-7385587/100000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt171.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt171.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (223065817/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1145546577/10000000000) := imul_nn (223065817/2000000000) (1145546577/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (59627811/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1939502217/10000000000) := imul_nn (59627811/312500000) (1939502217/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3012113829/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1738468803/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (371326217/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1200943517/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt172.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt172.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt172.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt172.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-684688303/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-41073747/625000000) := imul_px (-684688303/10000000000) (-41073747/625000000) hp17 hc17 (by norm_num)
  have hi17 : (2037797993/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1033550839/5000000000) := imul_nn (2037797993/10000000000) (1033550839/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1163712763/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1409878827/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2780450427/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (653609039/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt173.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt173.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-118390057/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-186408249/1000000000) := imul_px (-118390057/625000000) (-186408249/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (908674509/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (937264087/10000000000) := imul_nn (908674509/10000000000) (937264087/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (216592307/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (238918791/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (461140617/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2102654641/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt174.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt174.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt174.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt174.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-391453117/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1928932439/10000000000) := imul_px (-391453117/2000000000) (-1928932439/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-305881051/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-585530287/10000000000) := imul_px (-305881051/5000000000) (-585530287/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1524080971/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-38930291/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1538681417/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (723955799/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt175.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt175.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt175.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt175.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-21136197/200000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1027945973/10000000000) := imul_px (-21136197/200000000) (-1027945973/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1695589357/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-5204913/31250000) := imul_px (-1695589357/10000000000) (-5204913/31250000) hp20 hs20 (by norm_num)
  have hS20 : (-2580890821/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-125075203/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1381773477/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (390841367/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt176.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt176.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt176.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt176.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (1449253/62500000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (63534767/2500000000) := imul_nn (1449253/62500000) (63534767/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-240407679/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-474512271/2500000000) := imul_px (-240407679/1250000000) (-474512271/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2349010341/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-87353209/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-108297591/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (56157751/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt177.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt177.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt177.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt177.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (650562751/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1331023427/10000000000) := imul_nn (650562751/5000000000) (1331023427/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1354994009/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-331264139/2500000000) := imul_px (-1354994009/10000000000) (-331264139/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-1047884839/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-416040753/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-474120491/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-253779761/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (35884163554190353567/819200000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (35884163554190353567/819200000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3200561/524288) (3206095/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12513/2048) (2767/524288) (by norm_num) hx23
  have hc23r : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464818647/2500000000) := cos_encl2 _ (12513/2048) (isub (492046713/500000000) (2464818647/2500000000) (imul_nn (9850035833/10000000000) (1970034603/2000000000) pt178.1 hd23.1 (by norm_num)) (imul_nx (-9101573/10000000000) (9101573/10000000000) pt178.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1672545853/10000000000) := sin_encl2 _ (12513/2048) (iadd (-888270541/5000000000) (-1672545853/10000000000) (imul_py (-1724555477/10000000000) (-862265729/5000000000) pt178.2 hd23.1 (by norm_num)) (imul_px (-10397121/2000000000) (10397121/2000000000) pt178.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2464818647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1672545853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (896665209/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (909408379/5000000000) := imul_nn (896665209/5000000000) (909408379/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-40966537/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-152395457/5000000000) := imul_px (-40966537/1250000000) (-152395457/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (745445579/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (280555201/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-111210713/500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1573689719/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp155 rp156 h1 h2
  have hx24r : (72742474122812505889/1638400000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (72742474122812505889/1638400000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (109079/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (863/2048) (1385/262144) (by norm_num) hx24
  have hc24r : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (285838639/312500000) := cos_encl2 _ (863/2048) (isub (455174423/500000000) (285838639/312500000) (imul_nn (9125098773/10000000000) (1825045227/2000000000) pt179.1 hd24.1 (by norm_num)) (imul_px (-21610313/10000000000) (21610313/10000000000) pt179.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2069237199/5000000000) := sin_encl2 _ (863/2048) (iadd (4041993677/10000000000) (2069237199/5000000000) (imul_nn (4090205493/10000000000) (2045131291/5000000000) pt179.2 hd24.1 (by norm_num)) (imul_px (-6026477/1250000000) (6026477/1250000000) pt179.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (285838639/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2069237199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (40526199/250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1649115707/10000000000) := imul_nn (40526199/250000000) (1649115707/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (719753271/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (746140283/10000000000) := imul_nn (719753271/10000000000) (746140283/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2366493539/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (2980363/9765625) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1504460989/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-206887359/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp181 rp182 h1 h2
  have hx25r : (9209606094423327823/204800000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (46058894178051937591/1024000000000000000) := imul_nn (9209606094423327823/204800000000000000) (46058894178051937591/1024000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1034207/1048576) (1045537/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2031/2048) (5665/1048576) (by norm_num) hx25
  have hc25r : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103580387/2000000000) := cos_encl2 _ (2031/2048) (isub (67842347/125000000) (1103580387/2000000000) (imul_nn (5472604913/10000000000) (2736342391/5000000000) pt180.1 hd25.1 (by norm_num)) (imul_px (-45217153/10000000000) (45217153/10000000000) pt180.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (839913769/1000000000) := sin_encl2 _ (2031/2048) (iadd (1042485309/1250000000) (839913769/1000000000) (imul_nn (523090563/625000000) (4184785577/5000000000) pt180.2 hd25.1 (by norm_num)) (imul_px (-3695817/1250000000) (3695817/1250000000) pt180.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (67842347/125000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1103580387/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1042485309/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (839913769/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (94526331/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (243297303/2500000000) := imul_nn (94526331/1000000000) (243297303/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (1452519197/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (370337779/2500000000) := imul_nn (1452519197/10000000000) (370337779/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (3311756849/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1006270231/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-1623181/312500000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (8172521/125000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1855310739/10000000000) (-378394093/2500000000) hM hS25 (by norm_num)
  have e2 := imul_px (-72581553/1000000000) (9135984609/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (94526331/40000000) (243297303/100000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (21050456481/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (31952138537/10000000000) := iadd (21050456481/10000000000) (31952138537/10000000000) (iadd (-2581126269/10000000000) (7622408237/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46266358957/10000000000) (56245002873/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-18835107/625000000) (149637/62500000) hM hI25 (by norm_num)
  have f3 := icmul (1452519197/400000000) (370337779/100000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (9208639137/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (1011669233/500000000) := isub (9208639137/10000000000) (1011669233/500000000) (isub (46242417037/10000000000) (11309272917/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-448579403/10000000000) (-54001859/1250000000) hM hr25 (by norm_num)
  have u2 := imul_nn (5073045639/2500000000) (10349928281/5000000000) hT hi25 (by norm_num)
  have hY := iadd (19843603153/10000000000) (2026784169/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13205646913/10000000000) (6799494353/5000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-682810281/10000000000) (-82980833/1250000000) hM hi25 (by norm_num)
  have hYI := isub (13869493577/10000000000) (14281798987/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1955126886369/10000000000) (-977083409503/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5457162857/5000000000) (12008590699/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-190270839391/10000000000) (-92360109781/5000000000) hw hr25 (by norm_num)
  have g2 := imul_nn (792663381/5000000000) (444723481/2500000000) hwi hi25 (by norm_num)
  have hZ := iadd (-188685512629/10000000000) (-91470662819/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (206338233/2000000000) (292165773/2500000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-57924587901/2000000000) (-141923240937/5000000000) hw hi25 (by norm_num)
  have hZI := isub (284878173039/10000000000) (290791602597/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10287583927/10000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (21420532543/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3017333553/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (7133971607/5000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10287583927/10000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3017333553/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (69/128) (139/256) (14309/1024) (739747/4194304) (10287583927/10000000000) (3017333553/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (57209/4096) ≤ t) (h4 : t ≤ (114445/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57209/4096) ≤ t ∧ t ≤ (114445/8192) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (19827128526300315963/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7932722907928464713/819200000000000000) := imul_nn (19827128526300315963/2048000000000000000) (7932722907928464713/819200000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3563091/1048576) (3565997/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3481/1024) (1453/1048576) (by norm_num) hx2
  have hc2r : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832967569/5000000000) := cos_encl2 _ (3481/1024) (isub (-9673010733/10000000000) (-4832967569/5000000000) (imul_py (-4834738789/5000000000) (-9669468293/10000000000) pt132.1 hd2.1 (by norm_num)) (imul_nx (-706631/2000000000) (706631/2000000000) pt132.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2536344413/10000000000) := sin_encl2 _ (3481/1024) (iadd (-640786159/2500000000) (-2536344413/10000000000) (imul_py (-2549745749/10000000000) (-25497433/100000000) pt132.2 hd2.1 (by norm_num)) (imul_nx (-13398887/10000000000) (13398887/10000000000) pt132.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9673010733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4832967569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-640786159/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2536344413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6639141141/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6616342769/10000000000) := imul_px (-6639141141/10000000000) (-6616342769/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1759232929/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-868065209/5000000000) := imul_px (-1759232929/10000000000) (-868065209/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3360858859/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3383657231/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1759232929/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-868065209/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp90 rp91 h1 h2
  have hx3r : (31425255211180293101/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (25146136675344718111/1638400000000000000) := imul_nn (31425255211180293101/2048000000000000000) (25146136675344718111/1638400000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (22757/8192) (22787/8192) hx3r (by norm_num)
  have hd3 := dtrig _ (5693/2048) (15/8192) (by norm_num) hx3
  have hc3r : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9346088627/10000000000) := cos_encl2 _ (5693/2048) (isub (-9359066903/10000000000) (-9346088627/10000000000) (imul_py (-1870517121/2000000000) (-374102797/400000000) pt133.1 hd3.1 (by norm_num)) (imul_px (-3240649/5000000000) (3240649/5000000000) pt133.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (444597247/1250000000) := sin_encl2 _ (5693/2048) (iadd (3522521849/10000000000) (444597247/1250000000) (imul_nn (707929389/2000000000) (44245661/125000000) pt133.2 hd3.1 (by norm_num)) (imul_nx (-2140637/1250000000) (2140637/1250000000) pt133.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9359066903/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9346088627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3522521849/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444597247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2577156343/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2562560391/5000000000) := imul_px (-2577156343/5000000000) (-2562560391/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (482911907/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (122426373/625000000) := imul_nn (482911907/2500000000) (122426373/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-1793453827/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1741463551/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (172414699/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4453831/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (39654257052627234111/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1586544581584676671/81920000000000000) := imul_nn (39654257052627234111/2048000000000000000) (1586544581584676671/81920000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (537737/1048576) (542583/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1055/2048) (2423/1048576) (by norm_num) hx4
  have hc4r : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1089204721/1250000000) := cos_encl2 _ (1055/2048) (isub (8690846507/10000000000) (1089204721/1250000000) (imul_nn (217555763/250000000) (1740450751/2000000000) pt134.1 hd4.1 (by norm_num)) (imul_px (-11384013/10000000000) (11384013/10000000000) pt134.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (309165441/625000000) := sin_encl2 _ (1055/2048) (iadd (2453208193/5000000000) (309165441/625000000) (imul_nn (615815643/1250000000) (2463269149/5000000000) pt134.2 hd4.1 (by norm_num)) (imul_px (-10054379/5000000000) (10054379/5000000000) pt134.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8690846507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1089204721/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2453208193/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (309165441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1018006089/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (205243727/500000000) := imul_nn (1018006089/2500000000) (205243727/500000000) hp4 hc4 (by norm_num)
  have hi4 : (2298860877/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (466059437/2000000000) := imul_nn (2298860877/10000000000) (466059437/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2278570529/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2363410989/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (308909447/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (510597747/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp94 rp95 h1 h2
  have hx5r : (92074333532389050903/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (3683842437772448611/163840000000000000) := imul_nn (92074333532389050903/4096000000000000000) (3683842437772448611/163840000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3805835/1048576) (3811701/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7439/2048) (2933/1048576) (by norm_num) hx5
  have hc5r : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8806666731/10000000000) := cos_encl2 _ (7439/2048) (isub (-4416532673/5000000000) (-8806666731/10000000000) (imul_py (-8819883291/10000000000) (-4409924393/5000000000) pt135.1 hd5.1 (by norm_num)) (imul_nx (-2636411/2000000000) (2636411/2000000000) pt135.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4688023693/10000000000) := sin_encl2 _ (7439/2048) (iadd (-2368691397/5000000000) (-4688023693/10000000000) (imul_py (-2356356231/5000000000) (-188507761/400000000) pt135.2 hd5.1 (by norm_num)) (imul_nx (-6167583/2500000000) (6167583/2500000000) pt135.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4416532673/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8806666731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2368691397/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4688023693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-921579403/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-456533009/1250000000) := imul_px (-921579403/2500000000) (-456533009/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-15445779/78125000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-97209881/500000000) := imul_px (-15445779/78125000) (-97209881/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1407747083/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1288853083/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (61776983/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (121758223/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6r : (102504767475014365289/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (8202316498236264421/327680000000000000) := imul_nn (102504767475014365289/4096000000000000000) (8202316498236264421/327680000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3238013/524288) (3241347/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12655/2048) (1667/524288) (by norm_num) hx6
  have hc6r : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9949283503/10000000000) := cos_encl2 _ (12655/2048) (isub (9942632557/10000000000) (9949283503/10000000000) (imul_nn (2486483223/2500000000) (155405987/156250000) pt136.1 hd6.1 (by norm_num)) (imul_nx (-660067/2000000000) (660067/2000000000) pt136.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251589719/2500000000) := sin_encl2 _ (12655/2048) (iadd (-106961163/1000000000) (-251589719/2500000000) (imul_py (-1037987877/10000000000) (-1037982629/10000000000) pt136.2 hd6.1 (by norm_num)) (imul_px (-31623753/10000000000) (31623753/10000000000) pt136.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9942632557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9949283503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-106961163/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-251589719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3732069639/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3760799129/10000000000) := imul_nn (3732069639/10000000000) (3760799129/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-25269373/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-377747179/10000000000) := imul_px (-25269373/625000000) (-377747179/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (581080639/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1235973023/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11238237/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7220123/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp98 rp99 h1 h2
  have hx7r : (111323573717251968211/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (11134984350436863339/409600000000000000) := imul_nn (111323573717251968211/4096000000000000000) (11134984350436863339/409600000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1072621/524288) (1076243/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4197/2048) (1811/524288) (by norm_num) hx7
  have hc7r : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2286985093/5000000000) := cos_encl2 _ (4197/2048) (isub (-463532211/1000000000) (-2286985093/5000000000) (imul_py (-1151164971/2500000000) (-1151158103/2500000000) pt137.1 hd7.1 (by norm_num)) (imul_px (-15331113/5000000000) (15331113/5000000000) pt137.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2223169733/2500000000) := sin_encl2 _ (4197/2048) (iadd (1107601883/1250000000) (2223169733/2500000000) (imul_nn (8876720519/10000000000) (8876773477/10000000000) pt137.2 hd7.1 (by norm_num)) (imul_nx (-3181091/2000000000) (3181091/2000000000) pt137.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-463532211/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2286985093/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1107601883/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2223169733/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-805727663/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-315616837/2000000000) := imul_px (-805727663/5000000000) (-315616837/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (764276523/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3091512193/10000000000) := imul_nn (764276523/2500000000) (3091512193/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (71286723/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (893861861/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (786752997/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3322556129/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp100 rp101 h1 h2
  have hx8r : (118962771157908247309/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (47596337447530160303/1638400000000000000) := imul_nn (118962771157908247309/4096000000000000000) (47596337447530160303/1638400000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4100877/1048576) (4108531/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8017/2048) (3827/1048576) (by norm_num) hx8
  have hc8r : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7132950743/10000000000) := cos_encl2 _ (8017/2048) (isub (-7183967073/10000000000) (-7132950743/10000000000) (imul_py (-7158482747/10000000000) (-7158435069/10000000000) pt138.1 hd8.1 (by norm_num)) (imul_nx (-12742163/5000000000) (12742163/5000000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6956385707/10000000000) := sin_encl2 _ (8017/2048) (iadd (-700868501/1000000000) (-6956385707/10000000000) (imul_py (-1745639653/2500000000) (-1396502421/2000000000) pt138.2 hd8.1 (by norm_num)) (imul_nx (-13063199/5000000000) (13063199/5000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7183967073/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7132950743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-700868501/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6956385707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-18582531/80000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2287660951/10000000000) := imul_px (-18582531/80000000) (-2287660951/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-283267729/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2231033483/10000000000) := imul_px (-283267729/1250000000) (-2231033483/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-321989829/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-139379909/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (220217539/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (545761323/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (31425255211193565589/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (50292273350669133679/1638400000000000000) := imul_nn (31425255211193565589/1024000000000000000) (50292273350669133679/1638400000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (22757/4096) (22787/4096) hx9r (by norm_num)
  have hd9 := dtrig _ (5693/1024) (15/4096) (by norm_num) hx9
  have hc9r : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7518418257/10000000000) := cos_encl2 _ (5693/1024) (isub (7469874487/10000000000) (7518418257/10000000000) (imul_nn (1498824249/2000000000) (7494171499/10000000000) pt139.1 hd9.1 (by norm_num)) (imul_nx (-12123379/5000000000) (12123379/5000000000) pt139.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3296746219/5000000000) := sin_encl2 _ (5693/1024) (iadd (-6648425789/10000000000) (-3296746219/5000000000) (imul_py (-6620981313/10000000000) (-3310468457/5000000000) pt139.2 hd9.1 (by norm_num)) (imul_px (-6861119/2500000000) (6861119/2500000000) pt139.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7469874487/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7518418257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6648425789/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3296746219/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (561567199/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (456071409/2000000000) := imul_nn (561567199/2500000000) (456071409/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-504121481/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1982731617/10000000000) := imul_px (-504121481/2500000000) (-1982731617/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (636319651/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (177311591/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-141951971/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-891208971/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp104 rp105 h1 h2
  have hx10r : (13172859058504282999/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (26351935096780567941/819200000000000000) := imul_nn (13172859058504282999/409600000000000000) (26351935096780567941/819200000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (390135/524288) (394249/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (383/512) (2057/524288) (by norm_num) hx10
  have hc10r : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1839218847/2500000000) := cos_encl2 _ (383/512) (isub (7303444157/10000000000) (1839218847/2500000000) (imul_nn (7330131563/10000000000) (3665093991/5000000000) pt140.1 hd10.1 (by norm_num)) (imul_px (-13343703/5000000000) (13343703/5000000000) pt140.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1707710797/2500000000) := sin_encl2 _ (383/512) (iadd (3386636039/5000000000) (1707710797/2500000000) (imul_nn (212563483/312500000) (680208381/1000000000) pt140.2 hd10.1 (by norm_num)) (imul_px (-14379689/5000000000) (14379689/5000000000) pt140.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7303444157/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1839218847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3386636039/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1707710797/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (129578363/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (526823243/2500000000) := imul_nn (129578363/625000000) (526823243/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (480688009/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1956617053/10000000000) := imul_nn (480688009/2500000000) (1956617053/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2709573459/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2993850927/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (196784067/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (532704041/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11r : (68590595330734200853/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (54885424899102330807/1638400000000000000) := imul_nn (68590595330734200853/2048000000000000000) (54885424899102330807/1638400000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1088197/524288) (1092411/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4259/2048) (2107/524288) (by norm_num) hx11
  have hc11r : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209025677/2500000000) := cos_encl2 _ (4259/2048) (isub (-2453168381/5000000000) (-1209025677/2500000000) (imul_py (-1217809851/2500000000) (-2435600033/5000000000) pt141.1 hd11.1 (by norm_num)) (imul_px (-17548679/5000000000) (17548679/5000000000) pt141.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2188226239/2500000000) := sin_encl2 _ (4259/2048) (iadd (2178420379/2500000000) (2188226239/2500000000) (imul_nn (8733257973/10000000000) (8733328499/10000000000) pt141.2 hd11.1 (by norm_num)) (imul_nx (-19576457/10000000000) (19576457/10000000000) pt141.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2453168381/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1209025677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2178420379/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2188226239/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-266897131/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1303117607/10000000000) := imul_px (-266897131/2000000000) (-1303117607/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2347955057/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (476144491/2000000000) := imul_nn (2347955057/10000000000) (476144491/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (343771951/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (42268333/250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (125403653/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3446130537/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12r : (142159024527668087167/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (56877028307017971877/1638400000000000000) := imul_nn (142159024527668087167/4096000000000000000) (56877028307017971877/1638400000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3450633/1048576) (3459319/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1687/512) (4343/1048576) (by norm_num) hx12
  have hc12r : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617266897/625000000) := cos_encl2 _ (1687/512) (isub (-4944503307/5000000000) (-617266897/625000000) (imul_py (-9882680867/10000000000) (-9882596099/10000000000) pt142.1 hd12.1 (by norm_num)) (imul_nx (-6325747/10000000000) (6325747/10000000000) pt142.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92896631/625000000) := sin_encl2 _ (1687/512) (iadd (-392055881/2500000000) (-92896631/625000000) (imul_py (-1527291361/10000000000) (-1527278259/10000000000) pt142.2 hd12.1 (by norm_num)) (imul_nx (-40932163/10000000000) (40932163/10000000000) pt142.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4944503307/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-617266897/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-392055881/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-92896631/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-513122671/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2537554817/10000000000) := imul_px (-513122671/2000000000) (-2537554817/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-81372283/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-190946813/5000000000) := imul_px (-81372283/2000000000) (-190946813/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1190525551/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-846821497/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (272822991/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3064236911/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp110 rp111 h1 h2
  have hx13r : (146738187790963408191/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (5870912584295756027/163840000000000000) := imul_nn (146738187790963408191/4096000000000000000) (5870912584295756027/163840000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4622985/1048576) (4631927/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4519/1024) (4471/1048576) (by norm_num) hx13
  have hc13r : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-581554621/2000000000) := cos_encl2 _ (4519/1024) (isub (-1494643109/5000000000) (-581554621/2000000000) (imul_py (-368567883/1250000000) (-2948516259/10000000000) pt143.1 hd13.1 (by norm_num)) (imul_nx (-20371577/5000000000) (20371577/5000000000) pt143.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9542763129/10000000000) := sin_encl2 _ (4519/1024) (iadd (-597999653/625000000) (-9542763129/10000000000) (imul_py (-477771111/500000000) (-9555335357/10000000000) pt143.2 hd13.1 (by norm_num)) (imul_nx (-3143057/2500000000) (3143057/2500000000) pt143.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1494643109/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-581554621/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-597999653/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9542763129/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-742559641/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-715109379/10000000000) := imul_px (-742559641/10000000000) (-715109379/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2376756857/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-586713541/2500000000) := imul_px (-2376756857/10000000000) (-586713541/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-241635649/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-390482719/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (351473053/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (717382747/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (1887222884623820411/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (7550672902198012891/204800000000000000) := imul_nn (1887222884623820411/51200000000000000) (7550672902198012891/204800000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2854163/524288) (2858733/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5579/1024) (2285/524288) (by norm_num) hx14
  have hc14r : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1686126167/2500000000) := cos_encl2 _ (5579/1024) (isub (3339914259/5000000000) (1686126167/2500000000) (imul_nn (3356067359/5000000000) (1678049617/2500000000) pt144.1 hd14.1 (by norm_num)) (imul_nx (-161531/50000000) (161531/50000000) pt144.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3691629609/5000000000) := sin_encl2 _ (5579/1024) (iadd (-7441837057/10000000000) (-3691629609/5000000000) (imul_py (-3706291669/5000000000) (-7412512937/10000000000) pt144.2 hd14.1 (by norm_num)) (imul_px (-29253719/10000000000) (29253719/10000000000) pt144.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3339914259/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1686126167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7441837057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3691629609/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1577524893/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (804653027/5000000000) := imul_nn (1577524893/10000000000) (804653027/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-355139303/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-871824417/5000000000) := imul_px (-355139303/2000000000) (-871824417/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-355560299/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (23687589/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-712111731/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1026266087/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp114 rp115 h1 h2
  have hx15r : (154924843954802612639/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (242127191613472451/6400000000000000) := imul_nn (154924843954802612639/4096000000000000000) (242127191613472451/6400000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (130371/1048576) (139965/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (33/256) (4797/1048576) (by norm_num) hx15
  have hc15r : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961455867/5000000000) := cos_encl2 _ (33/256) (isub (7928837/8000000) (4961455867/5000000000) (imul_nn (77475993/78125000) (61981443/62500000) pt145.1 hd15.1 (by norm_num)) (imul_px (-2940427/5000000000) (2940427/5000000000) pt145.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1330863637/10000000000) := sin_encl2 _ (33/256) (iadd (6200569/50000000) (1330863637/10000000000) (imul_nn (160685249/1250000000) (257099089/2000000000) pt145.2 hd15.1 (by norm_num)) (imul_px (-354439/78125000) (354439/78125000) pt145.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (7928837/8000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961455867/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (6200569/50000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1330863637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (225395037/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2280649903/10000000000) := imul_nn (225395037/1000000000) (2280649903/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (141012103/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (305881389/10000000000) := imul_nn (141012103/5000000000) (305881389/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1898390071/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2328025081/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-142774907/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-360192349/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp116 rp117 h1 h2
  have hx16r : (79308514105280955989/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (15865445815841708241/409600000000000000) := imul_nn (79308514105280955989/2048000000000000000) (15865445815841708241/409600000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (537737/524288) (542583/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1055/1024) (2423/524288) (by norm_num) hx16
  have hc16r : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1296367677/2500000000) := cos_encl2 _ (1055/1024) (isub (5106162499/10000000000) (1296367677/2500000000) (imul_nn (2572894563/5000000000) (5145844081/10000000000) pt146.1 hd16.1 (by norm_num)) (imul_px (-39626627/10000000000) (39626627/10000000000) pt146.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2149544707/2500000000) := sin_encl2 _ (1055/1024) (iadd (8550524163/10000000000) (2149544707/2500000000) (imul_nn (8574305711/10000000000) (53589983/62500000) pt146.2 hd16.1 (by norm_num)) (imul_px (-5945387/2500000000) (5945387/2500000000) pt146.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5106162499/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1296367677/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8550524163/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2149544707/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1120962783/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (575385583/5000000000) := imul_nn (1120962783/10000000000) (575385583/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (75084327/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (477031731/2500000000) := imul_nn (75084327/400000000) (477031731/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1509676427/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3478796247/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (734908919/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (593871113/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp118 rp119 h1 h2
  have hx17r : (40521325550014571171/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (64849420232123213679/1638400000000000000) := imul_nn (40521325550014571171/1024000000000000000) (64849420232123213679/1638400000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (981501/524288) (986627/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (961/512) (2563/524288) (by norm_num) hx17
  have hc17r : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-593463137/2000000000) := cos_encl2 _ (961/512) (isub (-61211519/200000000) (-593463137/2000000000) (imul_py (-120558553/400000000) (-301392781/1000000000) pt147.1 hd17.1 (by norm_num)) (imul_px (-372897/80000000) (372897/80000000) pt147.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4774861613/5000000000) := sin_encl2 _ (961/512) (iadd (4760070779/5000000000) (4774861613/5000000000) (imul_nn (381395017/400000000) (9534989359/10000000000) pt147.2 hd17.1 (by norm_num)) (imul_nx (-14733867/10000000000) (14733867/10000000000) pt147.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-61211519/200000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-593463137/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4760070779/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4774861613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-328607987/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-315087921/5000000000) := imul_px (-328607987/5000000000) (-315087921/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (404362991/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2050669791/10000000000) := imul_nn (404362991/2000000000) (2050669791/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (29526711/125000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (569724081/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1378361937/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3238412017/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp120 rp121 h1 h2
  have hx18r : (20669409737178483727/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (3307885958325290317/81920000000000000) := imul_nn (20669409737178483727/512000000000000000) (3307885958325290317/81920000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1400281/524288) (1405479/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (685/256) (2599/524288) (by norm_num) hx18
  have hc18r : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-445609963/500000000) := cos_encl2 _ (685/256) (isub (-1119604919/1250000000) (-445609963/500000000) (imul_py (-2233643549/2500000000) (-279202013/312500000) pt148.1 hd18.1 (by norm_num)) (imul_px (-5566289/2500000000) (5566289/2500000000) pt148.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267884751/5000000000) := sin_encl2 _ (685/256) (iadd (2223566693/5000000000) (2267884751/5000000000) (imul_nn (89828477/200000000) (2245739519/5000000000) pt148.2 hd18.1 (by norm_num)) (imul_nx (-1384077/312500000) (1384077/312500000) pt148.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1119604919/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-445609963/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2223566693/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2267884751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-932290761/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1834456741/10000000000) := imul_px (-932290761/5000000000) (-1834456741/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (915382789/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (944229507/10000000000) := imul_nn (915382789/10000000000) (944229507/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (248777679/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (63385229/625000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3672106663/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1045660381/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp122 rp123 h1 h2
  have hx19r : (168448409559079032291/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (8424407974270144213/204800000000000000) := imul_nn (168448409559079032291/4096000000000000000) (8424407974270144213/204800000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1796015/524288) (1801297/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3513/1024) (2641/524288) (by norm_num) hx19
  have hc19r : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2392652219/2500000000) := cos_encl2 _ (3513/1024) (isub (-1199931177/1250000000) (-2392652219/2500000000) (imul_py (-9585089951/10000000000) (-9584968341/10000000000) pt149.1 hd19.1 (by norm_num)) (imul_nx (-2871893/2000000000) (2871893/2000000000) pt149.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2802303637/10000000000) := sin_encl2 _ (3513/1024) (iadd (-2898905901/10000000000) (-2802303637/10000000000) (imul_py (-2850622853/10000000000) (-570117337/2000000000) pt149.2 hd19.1 (by norm_num)) (imul_nx (-6035381/1250000000) (6035381/1250000000) pt149.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1199931177/1250000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2392652219/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2898905901/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2802303637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-970271727/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1912585431/10000000000) := imul_px (-970271727/5000000000) (-1912585431/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-146504571/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-560010881/10000000000) := imul_px (-146504571/2500000000) (-560010881/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-22546689/156250000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-898421767/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3086088379/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3622630643/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp124 rp125 h1 h2
  have hx20r : (171382847637696380241/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (68569316009397808543/1638400000000000000) := imul_nn (171382847637696380241/4096000000000000000) (68569316009397808543/1638400000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1085905/262144) (1088559/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (4247/1024) (1327/262144) (by norm_num) hx20
  have hc20r : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5310725913/10000000000) := cos_encl2 _ (4247/1024) (isub (-5396306303/10000000000) (-5310725913/10000000000) (imul_py (-1070710081/2000000000) (-5353481811/10000000000) pt150.1 hd20.1 (by norm_num)) (imul_nx (-21377949/5000000000) (21377949/5000000000) pt150.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1052382851/1250000000) := sin_encl2 _ (4247/1024) (iadd (-8473371479/10000000000) (-1052382851/1250000000) (imul_py (-8446271253/10000000000) (-4223081517/5000000000) pt150.2 hd20.1 (by norm_num)) (imul_nx (-13550113/5000000000) (13550113/5000000000) pt150.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5396306303/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5310725913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8473371479/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1052382851/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-66306839/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-206387213/2000000000) := imul_px (-66306839/625000000) (-206387213/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1665857931/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-102245139/625000000) := imul_px (-1665857931/10000000000) (-102245139/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-31298719/125000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-241294729/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (88764403/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1986708419/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp126 rp127 h1 h2
  have hx21r : (174174084139665415529/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (435537962981699753/10240000000000000) := imul_nn (174174084139665415529/4096000000000000000) (435537962981699753/10240000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5058177/1048576) (5069183/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4945/1024) (5503/1048576) (by norm_num) hx21
  have hc21r : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1216601557/10000000000) := cos_encl2 _ (4945/1024) (isub (222467639/2000000000) (1216601557/10000000000) (imul_nn (1164461857/10000000000) (232895579/2000000000) pt151.1 hd21.1 (by norm_num)) (imul_nx (-26061831/5000000000) (26061831/5000000000) pt151.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2481430027/2500000000) := sin_encl2 _ (4945/1024) (iadd (-621129963/625000000) (-2481430027/2500000000) (imul_py (-4965984073/5000000000) (-993183137/1000000000) pt151.2 hd21.1 (by norm_num)) (imul_px (-3055631/5000000000) (3055631/5000000000) pt151.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (222467639/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1216601557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-621129963/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2481430027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (105224731/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (232929753/10000000000) := imul_nn (105224731/5000000000) (232929753/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1902738301/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-938951153/5000000000) := imul_px (-1902738301/10000000000) (-938951153/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1146724029/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1697428079/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-482507853/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (108806113/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp128 rp129 h1 h2
  have hx22r : (176835447714121951957/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (70750870714939026357/1638400000000000000) := imul_nn (176835447714121951957/4096000000000000000) (70750870714939026357/1638400000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2869549/524288) (2875091/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (2805/512) (2771/524288) (by norm_num) hx22
  have hc22r : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6971578699/10000000000) := cos_encl2 _ (2805/512) (isub (6895310469/10000000000) (6971578699/10000000000) (imul_nn (6933396163/10000000000) (1386698601/2000000000) pt152.1 hd22.1 (by norm_num)) (imul_nx (-19042847/5000000000) (19042847/5000000000) pt152.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-896158823/1250000000) := sin_encl2 _ (2805/512) (iadd (-3621330951/5000000000) (-896158823/1250000000) (imul_py (-7206016567/10000000000) (-7205915919/10000000000) pt152.2 hd22.1 (by norm_num)) (imul_px (-7329067/2000000000) (7329067/2000000000) pt152.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6895310469/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6971578699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3621330951/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-896158823/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (635896069/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (650740727/5000000000) := imul_nn (635896069/5000000000) (650740727/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-676044161/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1322322179/10000000000) := imul_px (-676044161/5000000000) (-1322322179/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-12770699/125000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-3167573/80000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-73383847/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-606758033/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp130 rp131 h1 h2
  have hx23r : (89689244299518368527/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (71768327108422845783/1638400000000000000) := imul_nn (89689244299518368527/2048000000000000000) (71768327108422845783/1638400000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3195227/524288) (3200677/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (3123/512) (2725/524288) (by norm_num) hx23
  have hc23r : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9841459967/10000000000) := cos_encl2 _ (3123/512) (isub (4911175677/5000000000) (9841459967/10000000000) (imul_nn (9831839259/10000000000) (4915986031/5000000000) pt153.1 hd23.1 (by norm_num)) (imul_nx (-1897581/2000000000) (1897581/2000000000) pt153.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1774339217/10000000000) := sin_encl2 _ (3123/512) (iadd (-1876567717/10000000000) (-1774339217/10000000000) (imul_py (-456366449/2500000000) (-912720569/5000000000) pt153.2 hd23.1 (by norm_num)) (imul_px (-51101921/10000000000) (51101921/10000000000) pt153.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4911175677/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9841459967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1876567717/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1774339217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (221019307/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1793429153/10000000000) := imul_nn (221019307/1250000000) (1793429153/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-341970731/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-319404761/10000000000) := imul_px (-341970731/10000000000) (-319404761/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (93312317/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (43671329/312500000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1088283453/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1532920827/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp183 rp184 h1 h2
  have hx24r : (181813281580321580209/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (72742474122854667427/1638400000000000000) := imul_nn (181813281580321580209/4096000000000000000) (72742474122854667427/1638400000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (425413/1048576) (436795/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (421/1024) (5691/1048576) (by norm_num) hx24
  have hc24r : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9188377187/10000000000) := cos_encl2 _ (421/1024) (isub (9144861501/10000000000) (9188377187/10000000000) (imul_nn (9166551839/10000000000) (9166686849/10000000000) pt154.1 hd24.1 (by norm_num)) (imul_px (-10845169/5000000000) (10845169/5000000000) pt154.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (809246179/2000000000) := sin_encl2 _ (421/1024) (iadd (3946670203/10000000000) (809246179/2000000000) (imul_nn (1998210559/5000000000) (199823999/500000000) pt154.2 hd24.1 (by norm_num)) (imul_px (-9950183/2000000000) (9950183/2000000000) pt154.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9144861501/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9188377187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (3946670203/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (809246179/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1608324791/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1636166739/10000000000) := imul_nn (1608324791/10000000000) (1636166739/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (43381791/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (144101799/2000000000) := imul_nn (43381791/625000000) (144101799/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (2354823327/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3033649267/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-5929833/40000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-101551479/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1386472517/10000000000) (-26675733/250000000) hM hS24 (by norm_num)
  have e2 := imul_px (-10355220607/5000000000) (-11346989379/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (4824974373/1250000000) (4908500217/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (16502881253/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (26853983037/10000000000) := iadd (16502881253/10000000000) (26853983037/10000000000) (iadd (-22096913731/10000000000) (-12414018699/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4111239249/1250000000) (2119055117/500000000) hT hS24 (by norm_num)
  have f2 := imul_nx (368124111/10000000000) (169382437/2500000000) hM hI24 (by norm_num)
  have f3 := icmul (130145373/78125000) (432305397/250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (3730042091/2500000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (5070874097/2000000000) := isub (3730042091/2500000000) (5070874097/2000000000) (isub (8053096061/2500000000) (42012978229/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-74777933/1000000000) (-72877217/1000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (9694644067/10000000000) (1006575341/1000000000) hT hi24 (by norm_num)
  have hY := iadd (8946864737/10000000000) (233424531/250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11231769161/5000000000) (1428612537/625000000) hT hr24 (by norm_num)
  have v2 := imul_py (-329295127/10000000000) (-9828687/312500000) hM hi24 (by norm_num)
  have hYI := isub (11389028153/5000000000) (23187095719/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-977101262287/5000000000) (-1953242674469/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (750182867/625000000) (13097190857/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-159870058599/5000000000) (-157072430809/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (416566737/5000000000) (943664383/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-79726745931/2500000000) (-62640239447/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (482615081/2500000000) (1071459403/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-140802049701/10000000000) (-135576264761/10000000000) hw hi24 (by norm_num)
  have hZI := isub (27501345017/2000000000) (142944968507/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10727074717/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (1330815407/625000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (380407441/1000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (14461679029/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10727074717/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (380407441/1000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (139/256) (35/64) (114445/8192) (2987505/16777216) (10727074717/10000000000) (380407441/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp88 rp89 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt157.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt157.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt157.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt157.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6635459389/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1653293263/2500000000) := imul_px (-6635459389/10000000000) (-1653293263/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-885587503/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1750068863/10000000000) := imul_px (-885587503/5000000000) (-1750068863/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3364540611/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (846706737/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-885587503/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1750068863/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp90 rp91 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt158.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt158.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt158.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt158.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5161305693/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5131364597/10000000000) := imul_px (-5161305693/10000000000) (-5131364597/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1913050681/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (60695791/312500000) := imul_nn (1913050681/10000000000) (60695791/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-898382541/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1744537649/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5675027/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (192196449/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp92 rp93 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt159.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt159.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt159.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt159.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4061392171/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2047542903/5000000000) := imul_nn (4061392171/10000000000) (2047542903/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2316069351/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2348980161/10000000000) := imul_nn (2316069351/10000000000) (2348980161/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2264627089/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2350548157/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1228972513/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (254117661/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp94 rp95 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt160.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt160.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt160.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt160.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3675888729/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3641526597/10000000000) := imul_px (-3675888729/10000000000) (-3641526597/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1997016573/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-196360101/1000000000) := imul_px (-1997016573/10000000000) (-196360101/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-35281541/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-32274461/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (460928453/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1443939/25000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp96 rp97 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt161.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt161.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt161.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt161.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1867187701/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (117592079/312500000) := imul_nn (1867187701/5000000000) (117592079/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-382109639/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1112593/31250000) := imul_px (-382109639/10000000000) (-1112593/31250000) hp6 hs6 (by norm_num)
  have hS6 : (1161556881/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (308996011/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (39409407/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2769323/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp98 rp99 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-203846749/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1597728613/10000000000) := imul_px (-203846749/1250000000) (-1597728613/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3046999637/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3081249717/10000000000) := imul_nn (3046999637/10000000000) (3081249717/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (69233977/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (34969579/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3125818451/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3302795557/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp100 rp101 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt163.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt163.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt163.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt163.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-461469497/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-568070177/2500000000) := imul_px (-461469497/2000000000) (-568070177/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2281815267/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-561692643/2500000000) := imul_px (-2281815267/10000000000) (-561692643/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-323001543/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1398041233/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (52750199/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (211204997/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp102 rp103 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt164.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt164.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt164.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt164.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1130416179/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1147480997/5000000000) := imul_nn (1130416179/5000000000) (1147480997/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-124991231/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-393219583/2000000000) := imul_px (-124991231/625000000) (-393219583/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (645824643/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (896920761/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9030129/78125000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-91007293/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp104 rp105 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt165.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt165.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt165.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt165.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2058086379/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (523006623/2500000000) := imul_nn (2058086379/10000000000) (523006623/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (387811263/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1972853253/10000000000) := imul_nn (387811263/2000000000) (1972853253/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1351955511/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2988947253/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (783199803/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1062780323/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt166.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt166.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt166.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt166.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-676442127/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-264315923/2000000000) := imul_px (-676442127/5000000000) (-264315923/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2337598593/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (474065967/2000000000) := imul_nn (2337598593/10000000000) (474065967/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (84439173/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (833683819/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (780199599/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1716555079/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt167.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt167.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt167.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt167.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2562335981/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-253411069/1000000000) := imul_px (-2562335981/10000000000) (-253411069/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-214094881/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-50362287/1250000000) := imul_px (-214094881/5000000000) (-50362287/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1211309213/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-216685763/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1346304317/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1515105931/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp110 rp111 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt168.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt168.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt168.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt168.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-144614557/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-139067839/2000000000) := imul_px (-144614557/2000000000) (-139067839/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-29784191/125000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2352810709/10000000000) := imul_px (-29784191/125000000) (-2352810709/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-967190999/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1562082247/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (154936677/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (677401153/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt169.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1592765577/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1624873283/10000000000) := imul_nn (1592765577/10000000000) (1624873283/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1761753491/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-345889833/2000000000) := imul_px (-1761753491/10000000000) (-345889833/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-341616421/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (15697759/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1451880137/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-263012003/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp114 rp115 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt170.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt170.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt170.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt170.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2251227237/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1139016631/5000000000) := imul_nn (2251227237/10000000000) (1139016631/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (302014351/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (325720983/10000000000) := imul_nn (302014351/10000000000) (325720983/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (29837669/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1170412149/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-574932893/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-726327029/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp116 rp117 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt171.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt171.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt171.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt171.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1103314657/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1133206883/10000000000) := imul_nn (1103314657/10000000000) (1133206883/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1887535831/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (15348881/80000000) := imul_nn (1887535831/10000000000) (15348881/80000000) hp16 hs16 (by norm_num)
  have hS16 : (3012925473/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3474031181/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (147534009/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (149035387/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp118 rp119 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt172.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt172.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt172.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt172.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-677152489/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-649947023/10000000000) := imul_px (-677152489/10000000000) (-649947023/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (125960623/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2044350749/10000000000) := imul_nn (125960623/625000000) (2044350749/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (291971623/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1412042079/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2753040013/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (647326769/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp120 rp121 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt173.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt173.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt173.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt173.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1872974497/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-460788629/2500000000) := imul_px (-1872974497/10000000000) (-460788629/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (44923643/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (28960673/312500000) := imul_nn (44923643/500000000) (28960673/312500000) hp18 hs18 (by norm_num)
  have hS18 : (462798487/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (490464821/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3651512873/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4163375381/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp122 rp123 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt174.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt174.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt174.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt174.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-386976497/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-953436753/5000000000) := imul_px (-386976497/2000000000) (-953436753/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-12095321/200000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-115766853/2000000000) := imul_px (-12095321/200000000) (-115766853/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-736041999/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-115742983/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3046746823/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (896135279/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp124 rp125 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt175.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt175.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt175.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt175.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1044514963/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1015986967/10000000000) := imul_px (-1044514963/10000000000) (-1015986967/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-837931467/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1646195083/10000000000) := imul_px (-837931467/5000000000) (-1646195083/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2516598961/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1941930831/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1370883889/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1938346033/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp126 rp127 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt176.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt176.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt176.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt176.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (2864239/125000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (251134589/10000000000) := imul_nn (2864239/125000000) (251134589/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1900524283/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1875609779/10000000000) := imul_px (-1900524283/10000000000) (-1875609779/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2287459841/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-845398121/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-264820197/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (31368127/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp128 rp129 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt177.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt177.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt177.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt177.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (642754829/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (16438113/125000000) := imul_nn (642754829/5000000000) (16438113/125000000) hp22 hc22 (by norm_num)
  have hi22 : (-1338731937/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1309153497/10000000000) := imul_px (-1338731937/10000000000) (-1309153497/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1001950183/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-187873601/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1868372331/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1246417243/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp130 rp131 h1 h2
  have hx23r : (35884163554190353567/819200000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44865786735743042523/1024000000000000000) := imul_nn (35884163554190353567/819200000000000000) (44865786735743042523/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3200561/524288) (3206095/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12513/2048) (2767/524288) (by norm_num) hx23
  have hc23r : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2464818647/2500000000) := cos_encl2 _ (12513/2048) (isub (492046713/500000000) (2464818647/2500000000) (imul_nn (9850035833/10000000000) (1970034603/2000000000) pt178.1 hd23.1 (by norm_num)) (imul_nx (-9101573/10000000000) (9101573/10000000000) pt178.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1672545853/10000000000) := sin_encl2 _ (12513/2048) (iadd (-888270541/5000000000) (-1672545853/10000000000) (imul_py (-1724555477/10000000000) (-862265729/5000000000) pt178.2 hd23.1 (by norm_num)) (imul_px (-10397121/2000000000) (10397121/2000000000) pt178.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (492046713/500000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2464818647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-888270541/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1672545853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1771499627/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1796675547/10000000000) := imul_nn (1771499627/10000000000) (1796675547/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-12949707/400000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-75270149/2500000000) := imul_px (-12949707/400000000) (-75270149/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (192387361/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (284185669/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1096057503/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1547497839/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp183 rp184 h1 h2
  have hx24r : (72742474122812505889/1638400000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45474772258461594487/1024000000000000000) := imul_nn (72742474122812505889/1638400000000000000) (45474772258461594487/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (109079/262144) (111849/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (863/2048) (1385/262144) (by norm_num) hx24
  have hc24r : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (285838639/312500000) := cos_encl2 _ (863/2048) (isub (455174423/500000000) (285838639/312500000) (imul_nn (9125098773/10000000000) (1825045227/2000000000) pt179.1 hd24.1 (by norm_num)) (imul_px (-21610313/10000000000) (21610313/10000000000) pt179.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2069237199/5000000000) := sin_encl2 _ (863/2048) (iadd (4041993677/10000000000) (2069237199/5000000000) (imul_nn (4090205493/10000000000) (2045131291/5000000000) pt179.2 hd24.1 (by norm_num)) (imul_px (-6026477/1250000000) (6026477/1250000000) pt179.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (455174423/500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (285838639/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4041993677/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (2069237199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1601048433/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (814384807/5000000000) := imul_nn (1601048433/10000000000) (814384807/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (710873383/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (736934719/10000000000) := imul_nn (710873383/10000000000) (736934719/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2370597877/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3049697959/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1481241623/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-10132039/125000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1393807271/10000000000) (-1074177163/10000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-20698326547/10000000000) (-2830959969/2500000000) hT hI24 (by norm_num)
  have e3 := icmul (4803145299/1250000000) (2443154421/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (8166514287/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (26692453697/10000000000) := iadd (8166514287/5000000000) (26692453697/10000000000) (iadd (-11046066909/5000000000) (-12398017039/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33118051029/10000000000) (42615359469/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (367286413/10000000000) (676973711/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (2132620149/1250000000) (2210804157/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (7377322031/5000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (3148388983/1250000000) := isub (7377322031/5000000000) (3148388983/1250000000) (isub (16220538659/5000000000) (1320252283/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-744398613/10000000000) (-725475071/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (9931140663/10000000000) (10297655171/10000000000) hT hi24 (by norm_num)
  have hY := iadd (183734841/200000000) (95721801/100000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2795898253/1250000000) (22759828523/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-84200549/2500000000) (-322114501/10000000000) hM hi24 (by norm_num)
  have hYI := isub (907572021/400000000) (23096630719/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391024705887/2000000000) (-244270432759/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2401151657/2000000000) (6550140381/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-318444579637/10000000000) (-312871034877/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (4267287/50000000) (965405173/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-317591122237/10000000000) (-38988203713/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (120136253/625000000) (85349357/400000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-72039920439/5000000000) (-138916279121/10000000000) hw hi24 (by norm_num)
  have hZI := isub (140838459169/10000000000) (146213574803/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10444191571/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (10508038507/5000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3695351129/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (7175073813/5000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10444191571/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3695351129/10000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (139/256) (35/64) (14309/1024) (2987505/16777216) (10444191571/10000000000) (3695351129/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp186 rp187 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt185.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt185.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt185.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt185.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3322188159/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-82730559/125000000) := imul_px (-3322188159/5000000000) (-82730559/125000000) hp2 hc2 (by norm_num)
  have hi2 : (-1677059253/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-410191009/2500000000) := imul_px (-1677059253/10000000000) (-410191009/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1677811841/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (42269441/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1677059253/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-410191009/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp189 rp190 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt188.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt188.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt188.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt188.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-509645679/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5059350643/10000000000) := imul_px (-509645679/1000000000) (-5059350643/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (201557419/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2062383743/10000000000) := imul_nn (201557419/1000000000) (2062383743/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-435208277/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1677795363/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (338514937/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (421619707/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp192 rp193 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt191.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt191.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt191.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt191.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2050364451/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2072060819/5000000000) := imul_nn (2050364451/5000000000) (2072060819/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (434893869/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (445158989/2000000000) := imul_nn (434893869/2000000000) (445158989/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1179947897/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (98653051/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1256492141/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (661853663/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp195 rp196 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt194.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt194.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt194.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt194.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1861633581/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1840162467/5000000000) := imul_px (-1861633581/5000000000) (-1840162467/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-373247943/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-36303857/200000000) := imul_px (-373247943/2000000000) (-36303857/200000000) hp5 hs5 (by norm_num)
  have hS5 : (-170421421/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1213998659/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (646744567/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (416110901/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp198 rp199 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt197.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt197.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt197.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt197.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3689577679/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3721617011/10000000000) := imul_nn (3689577679/10000000000) (3721617011/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-16673137/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-486085789/10000000000) := imul_px (-16673137/312500000) (-486085789/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2326206311/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (156726147/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (113204183/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (346136013/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp201 rp202 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt200.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt200.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt200.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt200.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1498925303/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1447045457/10000000000) := imul_px (-1498925303/10000000000) (-1447045457/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3084006733/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3126961823/10000000000) := imul_nn (3084006733/10000000000) (3126961823/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (51705063/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (212114579/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (799302729/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (868274459/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt203.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt203.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt203.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt203.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2394575161/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2345151149/10000000000) := imul_px (-2394575161/10000000000) (-2345151149/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-541778973/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-423268583/2000000000) := imul_px (-541778973/2500000000) (-423268583/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1567294153/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-642289127/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (64380939/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1356754921/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp207 rp208 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt206.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt206.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt206.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt206.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2139022227/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (273582081/1250000000) := imul_nn (2139022227/10000000000) (273582081/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-418964997/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2044591233/10000000000) := imul_px (-418964997/2000000000) (-2044591233/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (285864037/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (452039197/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1064729961/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-85979539/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp210 rp211 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt209.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt209.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt209.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt209.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2125697453/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2173378731/10000000000) := imul_nn (2125697453/10000000000) (2173378731/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (452470137/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1859573621/10000000000) := imul_nn (452470137/2500000000) (1859573621/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2697425527/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (24619657/80000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (745150587/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1171737309/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp212 rp213 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt15.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt15.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt15.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt15.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-307083471/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-147345271/1250000000) := imul_px (-307083471/2500000000) (-147345271/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2375963731/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2417703419/10000000000) := imul_nn (2375963731/10000000000) (2417703419/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1469091643/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1898694957/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1560557159/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (448680091/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp215 rp216 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt214.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt214.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt214.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt214.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-102262649/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-315902991/1250000000) := imul_px (-102262649/400000000) (-315902991/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-74783119/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-127179347/5000000000) := imul_px (-74783119/2500000000) (-127179347/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-543737291/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-628528971/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1410990921/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1667541017/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp218 rp219 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt217.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt217.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt217.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt217.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-853222309/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-100660887/1250000000) := imul_px (-853222309/10000000000) (-100660887/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2320983813/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2283568413/10000000000) := imul_px (-2320983813/10000000000) (-2283568413/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1940696891/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1433816067/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (500998029/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1051513621/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp221 rp222 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt220.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt220.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt220.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt220.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (183554807/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (378882211/2500000000) := imul_nn (183554807/1250000000) (378882211/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1837472323/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1792673153/10000000000) := imul_px (-1837472323/10000000000) (-1792673153/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-94451687/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (81712777/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-668237147/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-185289883/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp224 rp225 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt223.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt223.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt223.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt223.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (280176797/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (567155201/2500000000) := imul_nn (280176797/1250000000) (567155201/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (31718621/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (201334367/10000000000) := imul_nn (31718621/2000000000) (201334367/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1769155941/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2350333581/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1177881189/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-107965033/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp227 rp228 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt226.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt226.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt226.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt226.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1193014969/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1239693333/10000000000) := imul_nn (1193014969/10000000000) (1239693333/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (358460871/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (917230239/5000000000) := imul_nn (358460871/2000000000) (917230239/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (296217091/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1795013457/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (307211583/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1294635313/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp230 rp231 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt229.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt229.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt229.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt229.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-554926579/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-510306767/10000000000) := imul_px (-554926579/10000000000) (-510306767/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2027385263/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (82407301/400000000) := imul_nn (2027385263/10000000000) (82407301/400000000) hp17 hs17 (by norm_num)
  have hS17 : (2407244331/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3079720147/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2641808429/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1677408919/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp233 rp234 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt232.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt232.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt232.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt232.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-359531461/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-351570337/2000000000) := imul_px (-359531461/2000000000) (-351570337/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (991542287/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (259369433/2500000000) := imul_nn (991542287/10000000000) (259369433/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (304793513/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (660934231/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (908337679/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (439229557/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp236 rp237 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt235.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt235.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt235.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt235.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-973810807/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1916265661/10000000000) := imul_px (-973810807/5000000000) (-1916265661/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-97176399/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-11072407/250000000) := imul_px (-97176399/2000000000) (-11072407/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-334508647/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-594397199/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3147468721/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (394939929/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp239 rp240 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-114362961/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1098659387/10000000000) := imul_px (-114362961/1000000000) (-1098659387/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1593841933/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-38817357/250000000) := imul_px (-1593841933/10000000000) (-38817357/250000000) hp20 hs20 (by norm_num)
  have hS20 : (-1240832099/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-846528293/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (388406697/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (239670501/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp242 rp243 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt241.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt241.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt241.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt241.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (19157851/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (33940423/2500000000) := imul_nn (19157851/2000000000) (33940423/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-944786787/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-932384687/5000000000) := imul_px (-944786787/5000000000) (-932384687/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2385874943/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-778647447/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-167973393/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (132983909/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp245 rp246 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt244.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt244.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt244.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt244.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1174071811/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (608710627/5000000000) := imul_nn (1174071811/10000000000) (608710627/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-70533773/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1369000463/10000000000) := imul_px (-70533773/500000000) (-1369000463/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-302950783/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-8496841/250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-873311123/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-837064827/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp248 rp249 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt247.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt247.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt247.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt247.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1722617329/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (350590261/2000000000) := imul_nn (1722617329/10000000000) (350590261/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-223329739/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-80975677/2000000000) := imul_px (-223329739/5000000000) (-80975677/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (510814197/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (282615533/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-548320431/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-310485803/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2950647/16777216) := rpow_mid 24 (by norm_num) rp251 rp252 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt250.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt250.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt250.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt250.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1623104909/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (828227307/5000000000) := imul_nn (1623104909/10000000000) (828227307/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (291976091/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (313225377/5000000000) := imul_nn (291976091/5000000000) (313225377/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1066959553/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3069532279/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-804664771/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-307746229/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2885505/16777216) := rpow_mid 25 (by norm_num) rp254 rp255 h1 h2
  have hx25r : (2873249033172134387/64000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (36794969554078670669/819200000000000000) := imul_nn (2873249033172134387/64000000000000000) (36794969554078670669/819200000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (956525/1048576) (978835/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (945/1024) (11155/1048576) (by norm_num) hx25
  have hc25r : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (612031131/1000000000) := cos_encl2 _ (945/1024) (isub (2975163471/5000000000) (612031131/1000000000) (imul_nn (6035148363/10000000000) (6035489889/10000000000) pt253.1 hd25.1 (by norm_num)) (imul_px (-84821421/10000000000) (84821421/10000000000) pt253.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8037466143/10000000000) := sin_encl2 _ (945/1024) (iadd (3954300511/5000000000) (8037466143/10000000000) (imul_nn (3986403997/5000000000) (7973259171/10000000000) pt253.2 hd25.1 (by norm_num)) (imul_px (-16051743/2500000000) (16051743/2500000000) pt253.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (612031131/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8037466143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (63162801/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (526314643/5000000000) := imul_nn (63162801/625000000) (526314643/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (134319851/1000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (345589947/2500000000) := imul_nn (134319851/1000000000) (345589947/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (1572261961/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (824432313/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-33266379/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (76686733/1000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2824273/16777216) := rpow_mid 26 (by norm_num) rp257 rp258 h1 h2
  have hx26r : (23266067378004654717/512000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (37243301526133837211/819200000000000000) := imul_nn (23266067378004654717/512000000000000000) (37243301526133837211/819200000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1530119/1048576) (1553145/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3011/2048) (11513/1048576) (by norm_num) hx26
  have hc26r : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (222672277/2000000000) := cos_encl2 _ (3011/2048) (isub (178963529/2000000000) (222672277/2000000000) (imul_nn (251014813/2500000000) (502059889/5000000000) pt256.1 hd26.1 (by norm_num)) (imul_px (-109241607/10000000000) (109241607/10000000000) pt256.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245060543/1250000000) := sin_encl2 _ (3011/2048) (iadd (9937834851/10000000000) (1245060543/1250000000) (imul_nn (4974429869/5000000000) (9949459457/10000000000) pt256.2 hd26.1 (by norm_num)) (imul_px (-11024887/10000000000) (11024887/10000000000) pt256.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (222672277/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1245060543/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (148728223/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (187423021/10000000000) := imul_nn (148728223/10000000000) (187423021/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (412943501/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (209593229/1250000000) := imul_nn (412943501/2500000000) (209593229/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (658650429/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2154792293/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (346410743/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1221806581/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-488195129/2500000000) (-369847653/2500000000) hM hS26 (by norm_num)
  have e2 := imul_nn (19325930591/10000000000) (34097829657/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (1933466899/5000000000) (2436499273/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (21240083873/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (37491437591/10000000000) := iadd (21240083873/10000000000) (37491437591/10000000000) (iadd (694926003/400000000) (6523687809/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11482965609/2500000000) (60135328861/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-221452443/2000000000) (-622456803/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (5368265513/1250000000) (2724711977/625000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (2958927607/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (4574116743/2500000000) := isub (2958927607/10000000000) (4574116743/2500000000) (isub (46554319239/10000000000) (15310647769/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-84926057/10000000000) (-33405753/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (11518865393/5000000000) (23397072273/10000000000) hT hi26 (by norm_num)
  have hY := iadd (22952804729/10000000000) (23330260767/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (64823501/312500000) (2615274113/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-23742983/312500000) (-742007853/10000000000) hM hi26 (by norm_num)
  have hYI := isub (563271977/2000000000) (3375049569/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1949597097041/10000000000) (-973859424591/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13075561523/10000000000) (2834377289/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-36539937767/10000000000) (-14484038167/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2159787261/10000000000) (2376265153/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-17190075253/5000000000) (-26591811181/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (194470503/10000000000) (132806889/5000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-65379576131/2000000000) (-321719136217/10000000000) hw hi26 (by norm_num)
  have hZI := isub (1005980021/31250000) (327163494433/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4732380349/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (25929805063/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1151588601/5000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (8968443987/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4732380349/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1151588601/5000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (35/64) (141/256) (57155/4096) (2824273/16777216) (4732380349/5000000000) (1151588601/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp259 rp260 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt185.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt185.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt185.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt185.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-828301299/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3300274463/5000000000) := imul_px (-828301299/1250000000) (-3300274463/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1672524603/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1636327529/10000000000) := imul_px (-1672524603/10000000000) (-1636327529/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (421698701/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1699725537/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1672524603/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1636327529/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp261 rp262 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt188.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt188.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt188.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt188.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1014926419/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2518842773/5000000000) := imul_px (-1014926419/2000000000) (-2518842773/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (25086789/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1026775971/5000000000) := imul_nn (25086789/125000000) (1026775971/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1701042487/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-204779309/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (334418517/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (417224413/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp263 rp264 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt191.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt191.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt191.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt191.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (203929149/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2060870501/5000000000) := imul_nn (203929149/500000000) (2060870501/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1081363079/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3542039/16000000) := imul_nn (1081363079/5000000000) (3542039/16000000) hp4 hs4 (by norm_num)
  have hS4 : (2377540493/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (248350653/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (99885787/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (657749697/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp265 rp266 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt194.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt194.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt194.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt194.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-231245821/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3657259867/10000000000) := imul_px (-231245821/625000000) (-3657259867/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-370908767/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-360763361/2000000000) := imul_px (-370908767/2000000000) (-360763361/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1322392643/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1173753337/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16065021/250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (827181983/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp267 rp268 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt197.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt197.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt197.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt197.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (457980559/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (461957497/1250000000) := imul_nn (457980559/1250000000) (461957497/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-264909559/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-482695551/10000000000) := imul_px (-264909559/5000000000) (-482695551/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2341451829/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2521906639/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (56390861/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10765201/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp269 rp270 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt200.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt200.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt200.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt200.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-185946853/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-718043923/5000000000) := imul_px (-185946853/1250000000) (-718043923/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (191290837/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1551641591/5000000000) := imul_nn (191290837/625000000) (1551641591/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (170775401/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1085818793/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1586717557/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1723884807/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp271 rp272 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt203.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt203.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt203.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt203.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2375203609/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1163089453/5000000000) := imul_px (-2375203609/10000000000) (-1163089453/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-134349027/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-65600679/312500000) := imul_px (-134349027/625000000) (-65600679/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-380331651/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1240360113/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (511925341/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (674273943/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp273 rp274 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt206.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt206.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt206.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt206.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1060370817/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1084976047/5000000000) := imul_nn (1060370817/5000000000) (1084976047/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2076922329/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-202711767/1000000000) := imul_px (-2076922329/10000000000) (-202711767/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (59941503/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (929591981/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1053071647/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-84821223/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp275 rp276 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt209.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt209.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt209.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt209.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2106663747/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (134619877/625000000) := imul_nn (2106663747/10000000000) (134619877/625000000) hp10 hc10 (by norm_num)
  have hi10 : (896837349/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (460730693/2500000000) := imul_nn (896837349/5000000000) (460730693/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2706078777/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3083510013/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (740603051/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (291088247/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp277 rp278 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt15.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt15.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt15.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt15.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1216882061/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1167772509/10000000000) := imul_px (-1216882061/10000000000) (-1167772509/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2353812501/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (14969769/62500000) := imul_nn (2353812501/10000000000) (14969769/62500000) hp11 hs11 (by norm_num)
  have hS11 : (372299179/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (59866797/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (48350243/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (889879007/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp279 rp280 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt214.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt214.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt214.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt214.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-506374183/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-500562261/2000000000) := imul_px (-506374183/2000000000) (-500562261/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-296242987/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2015213/80000000) := imul_px (-296242987/10000000000) (-2015213/80000000) hp12 hs12 (by norm_num)
  have hS12 : (-1042674199/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-587073801/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (559634513/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3307614403/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp281 rp282 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt217.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt217.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt217.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt217.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-844716203/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-797259047/10000000000) := imul_px (-844716203/10000000000) (-797259047/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2297845021/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-565200779/2500000000) := imul_px (-2297845021/10000000000) (-565200779/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-943695201/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-86520803/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (62540943/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1046811287/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp283 rp284 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt220.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt220.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt220.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt220.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1453378543/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (749992953/5000000000) := imul_nn (1453378543/10000000000) (749992953/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-909313801/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-221785997/1250000000) := imul_px (-909313801/5000000000) (-221785997/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-434011859/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (57826529/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-659150029/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-727476689/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp285 rp286 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt223.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt223.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt223.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt223.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (554457349/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (448949733/2000000000) := imul_nn (554457349/2500000000) (448949733/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (156924331/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (7968631/400000000) := imul_nn (156924331/10000000000) (7968631/400000000) hp15 hs15 (by norm_num)
  have hS15 : (1783817537/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2360401723/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1161375727/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-264130457/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp287 rp288 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt226.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt226.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt226.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt226.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (73760223/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (4790389/39062500) := imul_nn (73760223/625000000) (4790389/39062500) hp16 hc16 (by norm_num)
  have hi16 : (886498643/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (907350003/5000000000) := imul_nn (886498643/5000000000) (907350003/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (592796221/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3586741307/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (611621559/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (321609773/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp289 rp290 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt229.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt229.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt229.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt229.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-274409421/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-504690179/10000000000) := imul_px (-274409421/5000000000) (-504690179/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2005071259/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1018753679/5000000000) := imul_nn (2005071259/10000000000) (1018753679/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2415162263/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (385256391/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1308346409/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (66478929/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp291 rp292 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt232.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt232.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt232.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt232.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-888737499/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-869058051/5000000000) := imul_px (-888737499/5000000000) (-869058051/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (49020507/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (205165993/2000000000) := imul_nn (49020507/500000000) (205165993/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (127537453/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (671967513/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1798551479/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (869955283/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp293 rp294 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt235.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt235.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt235.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt235.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-240668657/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1894351583/10000000000) := imul_px (-240668657/1250000000) (-1894351583/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-480325609/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-109457849/2500000000) := imul_px (-480325609/10000000000) (-109457849/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-1287661991/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-550416557/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3116777349/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3911945019/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp295 rp296 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-70645289/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1085877823/10000000000) := imul_px (-70645289/625000000) (-1085877823/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1575299177/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1534630573/10000000000) := imul_px (-1575299177/10000000000) (-1534630573/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-483597323/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-81814719/500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (385369543/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1188657223/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp297 rp298 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt241.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt241.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt241.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt241.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (47328409/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (67078341/5000000000) := imul_nn (47328409/5000000000) (67078341/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1867234533/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-230340469/1250000000) := imul_px (-1867234533/10000000000) (-230340469/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-2323329797/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-751068849/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-325756361/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (267295347/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp299 rp300 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt244.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt244.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt244.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt244.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (231996177/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1202809977/10000000000) := imul_nn (231996177/2000000000) (1202809977/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-69687239/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-27051401/200000000) := imul_px (-69687239/500000000) (-27051401/200000000) hp22 hs22 (by norm_num)
  have hS22 : (-72709307/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-299327721/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1719501141/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-204494839/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2983363/16777216) := rpow_mid 23 (by norm_num) rp301 rp302 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt247.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt247.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt247.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt247.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1701647571/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1731612059/10000000000) := imul_nn (1701647571/10000000000) (1731612059/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-441222147/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-399949721/10000000000) := imul_px (-441222147/10000000000) (-399949721/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (538298659/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (716142169/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-270090411/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1217929077/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2914243/16777216) := rpow_mid 24 (by norm_num) rp303 rp304 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt250.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt250.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt250.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt250.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (801540041/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (327203577/2000000000) := imul_nn (801540041/5000000000) (327203577/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (288373877/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (123744367/2000000000) := imul_nn (288373877/5000000000) (123744367/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (2141378741/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3068302223/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-791987767/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-299603621/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2849451/16777216) := rpow_mid 25 (by norm_num) rp305 rp306 h1 h2
  have hx25r : (2873249033172134387/64000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (36794969554078670669/819200000000000000) := imul_nn (2873249033172134387/64000000000000000) (36794969554078670669/819200000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (956525/1048576) (978835/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (945/1024) (11155/1048576) (by norm_num) hx25
  have hc25r : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (612031131/1000000000) := cos_encl2 _ (945/1024) (isub (2975163471/5000000000) (612031131/1000000000) (imul_nn (6035148363/10000000000) (6035489889/10000000000) pt253.1 hd25.1 (by norm_num)) (imul_px (-84821421/10000000000) (84821421/10000000000) pt253.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8037466143/10000000000) := sin_encl2 _ (945/1024) (iadd (3954300511/5000000000) (8037466143/10000000000) (imul_nn (3986403997/5000000000) (7973259171/10000000000) pt253.2 hd25.1 (by norm_num)) (imul_px (-16051743/2500000000) (16051743/2500000000) pt253.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2975163471/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (612031131/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (3954300511/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8037466143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (31186789/312500000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1039476823/10000000000) := imul_nn (31186789/312500000) (1039476823/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (331603791/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1365087387/10000000000) := imul_nn (331603791/2500000000) (1365087387/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3139355989/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2053889523/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-25756037/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (153176029/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2788557/16777216) := rpow_mid 26 (by norm_num) rp307 rp308 h1 h2
  have hx26r : (23266067378004654717/512000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (37243301526133837211/819200000000000000) := imul_nn (23266067378004654717/512000000000000000) (37243301526133837211/819200000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1530119/1048576) (1553145/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3011/2048) (11513/1048576) (by norm_num) hx26
  have hc26r : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (222672277/2000000000) := cos_encl2 _ (3011/2048) (isub (178963529/2000000000) (222672277/2000000000) (imul_nn (251014813/2500000000) (502059889/5000000000) pt256.1 hd26.1 (by norm_num)) (imul_px (-109241607/10000000000) (109241607/10000000000) pt256.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245060543/1250000000) := sin_encl2 _ (3011/2048) (iadd (9937834851/10000000000) (1245060543/1250000000) (imul_nn (4974429869/5000000000) (9949459457/10000000000) pt256.2 hd26.1 (by norm_num)) (imul_px (-11024887/10000000000) (11024887/10000000000) pt256.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (178963529/2000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (222672277/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9937834851/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (1245060543/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (73423677/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (185052853/10000000000) := imul_nn (73423677/5000000000) (185052853/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (815442547/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (41388539/250000000) := imul_nn (815442547/5000000000) (41388539/250000000) hp26 hs26 (by norm_num)
  have hS26 : (3286203343/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4292831899/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (343331181/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (484284341/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-96421029/500000000) (-731693713/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (3830824943/2000000000) (3378817323/1000000000) hT hI26 (by norm_num)
  have e3 := icmul (954507801/2500000000) (2405687089/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (21043735339/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (18568079991/5000000000) := iadd (21043735339/10000000000) (18568079991/5000000000) (iadd (3445140827/2000000000) (8081196451/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22916775461/5000000000) (11980312851/2000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-16996063/156250000) (-305779333/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (10600753111/2500000000) (538051007/125000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (850257257/2500000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (18586299843/10000000000) := isub (850257257/2500000000) (18586299843/10000000000) (isub (11611277397/2500000000) (60989312287/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-20782303/2500000000) (-32696481/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (22746387609/10000000000) (4620238177/2000000000) hT hi26 (by norm_num)
  have hY := iadd (22663258397/10000000000) (23035797923/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (512029763/2500000000) (2582201127/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-743700311/10000000000) (-363126759/5000000000) hM hi26 (by norm_num)
  have hYI := isub (277437257/1000000000) (1662950719/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-389918625951/2000000000) (-243464360237/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (283303833/200000000) (3815507889/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-18038888543/5000000000) (-1144067107/400000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2310179991/10000000000) (1263346377/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-6753519419/2000000000) (-26074984921/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (208012091/10000000000) (282428249/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-16138162257/500000000) (-39706239603/1250000000) hw hi26 (by norm_num)
  have hZI := isub (63571585783/2000000000) (323045673389/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9417606899/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (5144191423/2000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1378426861/5000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (9117258179/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9417606899/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1378426861/5000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (141/256) (71/128) (57155/4096) (2788557/16777216) (9417606899/10000000000) (1378426861/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

end RB2_H_c61
end EM

#print axioms EM.RB2_H_c61.tile0
#print axioms EM.RB2_H_c61.tile1
#print axioms EM.RB2_H_c61.tile2
#print axioms EM.RB2_H_c61.tile3
#print axioms EM.RB2_H_c61.tile4
#print axioms EM.RB2_H_c61.tile5
#print axioms EM.RB2_H_c61.tile6
#print axioms EM.RB2_H_c61.tile7
#print axioms EM.RB2_H_c61.tile8
#print axioms EM.RB2_H_c61.tile9
