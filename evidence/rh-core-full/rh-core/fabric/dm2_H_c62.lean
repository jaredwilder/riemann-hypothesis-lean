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
namespace RB2_H_c62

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

theorem pt0 : ((-969030909/1000000000) ≤ Real.cos (6945/2048) ∧ Real.cos (6945/2048) ≤ (-9690309089/10000000000)) ∧ ((-2469394611/10000000000) ≤ Real.sin (6945/2048) ∧ Real.sin (6945/2048) ≤ (-246939461/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (141/256) 141 256 (5726485/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 140 256 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-465344807/500000000) ≤ Real.cos (5667/2048) ∧ Real.cos (5667/2048) ≤ (-9306896139/10000000000)) ∧ ((1829049223/5000000000) ≤ Real.sin (5667/2048) ∧ Real.sin (5667/2048) ≤ (3658098447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (141/256) 141 256 (9160735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 140 256 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8780503323/10000000000) ≤ Real.cos (511/1024) ∧ Real.cos (511/1024) ≤ (2195125831/2500000000)) ∧ ((4785682959/10000000000) ≤ Real.sin (511/1024) ∧ Real.sin (511/1024) ≤ (59821037/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (141/256) 141 256 (7818373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 140 256 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1781160597/2000000000) ≤ Real.cos (7401/2048) ∧ Real.cos (7401/2048) ≤ (-1113225373/1250000000)) ∧ ((-4548260459/10000000000) ≤ Real.sin (7401/2048) ∧ Real.sin (7401/2048) ≤ (-2274130229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (141/256) 141 256 (1728543/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 140 256 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1984399777/2000000000) ≤ Real.cos (3153/512) ∧ Real.cos (3153/512) ≤ (4960999443/5000000000)) ∧ ((-623285273/5000000000) ≤ Real.sin (3153/512) ∧ Real.sin (3153/512) ≤ (-249314109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (141/256) 141 256 (3126789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 140 256 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4404134531/10000000000) ≤ Real.cos (4151/2048) ∧ Real.cos (4151/2048) ≤ (-440413453/1000000000)) ∧ ((4488975357/5000000000) ≤ Real.sin (4151/2048) ∧ Real.sin (4151/2048) ≤ (1795590143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (141/256) 141 256 (179517/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 140 256 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7326805147/10000000000) ≤ Real.cos (7967/2048) ∧ Real.cos (7967/2048) ≤ (-3663402573/5000000000)) ∧ ((-6805727467/10000000000) ≤ Real.sin (7967/2048) ∧ Real.sin (7967/2048) ≤ (-3402863733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (141/256) 141 256 (5337215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 140 256 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7323663151/10000000000) ≤ Real.cos (5667/1024) ∧ Real.cos (5667/1024) ≤ (457728947/625000000)) ∧ ((-3404554231/5000000000) ≤ Real.sin (5667/1024) ∧ Real.sin (5667/1024) ≤ (-6809108461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (141/256) 141 256 (5001967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 140 256 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((7506971089/10000000000) ≤ Real.cos (739/1024) ∧ Real.cos (739/1024) ≤ (750697109/1000000000)) ∧ ((3303232699/5000000000) ≤ Real.sin (739/1024) ∧ Real.sin (739/1024) ≤ (6606465399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (141/256) 141 256 (4719961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 140 256 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-92526359/200000000) ≤ Real.cos (2101/1024) ∧ Real.cos (2101/1024) ≤ (-4626317949/10000000000)) ∧ ((8865505187/10000000000) ≤ Real.sin (2101/1024) ∧ Real.sin (2101/1024) ≤ (2216376297/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (141/256) 141 256 (4478577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 140 256 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (141/256) 141 256 (4269007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 140 256 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-807950729/2500000000) ≤ Real.cos (8977/2048) ∧ Real.cos (8977/2048) ≤ (-646360583/2000000000)) ∧ ((-946337413/1000000000) ≤ Real.sin (8977/2048) ∧ Real.sin (8977/2048) ≤ (-9463374129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (141/256) 141 256 (4084891/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 140 256 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3242376399/5000000000) ≤ Real.cos (1387/256) ∧ Real.cos (1387/256) ≤ (6484752799/10000000000)) ∧ ((-1522471427/2000000000) ≤ Real.sin (1387/256) ∧ Real.sin (1387/256) ≤ (-3806178567/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (141/256) 141 256 (1960757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 140 256 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9952354167/10000000000) ≤ Real.cos (25/256) ∧ Real.cos (25/256) ≤ (1244044271/1250000000)) ∧ ((195002207/2000000000) ≤ Real.sin (25/256) ∧ Real.sin (25/256) ≤ (243752759/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (141/256) 141 256 (943823/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 140 256 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1353835873/2500000000) ≤ Real.cos (2045/2048) ∧ Real.cos (2045/2048) ≤ (5415343493/10000000000)) ∧ ((4203393119/5000000000) ≤ Real.sin (2045/2048) ∧ Real.sin (2045/2048) ≤ (8406786239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (141/256) 141 256 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 140 256 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (141/256) 141 256 (3523801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 140 256 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-8778208191/10000000000) ≤ Real.cos (5411/2048) ∧ Real.cos (5411/2048) ≤ (-877820819/1000000000)) ∧ ((4789891539/10000000000) ≤ Real.sin (5411/2048) ∧ Real.sin (5411/2048) ≤ (239494577/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (141/256) 141 256 (1707297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 140 256 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9675673719/10000000000) ≤ Real.cos (6957/2048) ∧ Real.cos (6957/2048) ≤ (-4837836859/5000000000)) ∧ ((-2526131051/10000000000) ≤ Real.sin (6957/2048) ∧ Real.sin (6957/2048) ≤ (-50522621/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (141/256) 141 256 (3314409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 140 256 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (141/256) 141 256 (1611041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 140 256 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((81465951/1000000000) ≤ Real.cos (4909/1024) ∧ Real.cos (4909/1024) ≤ (814659511/10000000000)) ∧ ((-4983380627/5000000000) ≤ Real.sin (4909/1024) ∧ Real.sin (4909/1024) ≤ (-9966761253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (141/256) 141 256 (3136649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 140 256 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((41701801/62500000) ≤ Real.cos (11147/2048) ∧ Real.cos (11147/2048) ≤ (6672288161/10000000000)) ∧ ((-744852809/1000000000) ≤ Real.sin (11147/2048) ∧ Real.sin (11147/2048) ≤ (-7448528089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (141/256) 141 256 (1528651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1547223/8388608) :=
  rpow_hi 22 (by norm_num) (35/64) 140 256 (1547223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((2439902421/2500000000) ≤ Real.cos (6209/1024) ∧ Real.cos (6209/1024) ≤ (1951921937/2000000000)) ∧ ((-1089726893/5000000000) ≤ Real.sin (6209/1024) ∧ Real.sin (6209/1024) ≤ (-435890757/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (141/256) 141 256 (1491679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (94379/524288) :=
  rpow_hi 23 (by norm_num) (35/64) 140 256 (94379/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9306863549/10000000000) ≤ Real.cos (767/2048) ∧ Real.cos (767/2048) ≤ (186137271/200000000)) ∧ ((45727267/125000000) ≤ Real.sin (767/2048) ∧ Real.sin (767/2048) ≤ (3658181361/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (141/256) 141 256 (1457119/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2950647/16777216) :=
  rpow_hi 24 (by norm_num) (35/64) 140 256 (2950647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((5866764609/10000000000) ≤ Real.cos (1933/2048) ∧ Real.cos (1933/2048) ≤ (586676461/1000000000)) ∧ ((4049107093/5000000000) ≤ Real.sin (1933/2048) ∧ Real.sin (1933/2048) ≤ (8098214187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (141/256) 141 256 (1424723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2885505/16777216) :=
  rpow_hi 25 (by norm_num) (35/64) 140 256 (2885505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((197536643/2500000000) ≤ Real.cos (3055/2048) ∧ Real.cos (3055/2048) ≤ (790146573/10000000000)) ∧ ((9968734543/10000000000) ≤ Real.sin (3055/2048) ∧ Real.sin (3055/2048) ≤ (623045909/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (141/256) 141 256 (348569/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2824273/16777216) :=
  rpow_hi 26 (by norm_num) (35/64) 140 256 (2824273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-2162528837/5000000000) ≤ Real.cos (4133/2048) ∧ Real.cos (4133/2048) ≤ (-4325057673/10000000000)) ∧ ((9016311669/10000000000) ≤ Real.sin (4133/2048) ∧ Real.sin (4133/2048) ≤ (901631167/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2731185/16777216) ≤ (((27:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (141/256) 141 256 (2731185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (691645/4194304) :=
  rpow_hi 27 (by norm_num) (35/64) 140 256 (691645/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-8163614363/10000000000) ≤ Real.cos (5173/2048) ∧ Real.cos (5173/2048) ≤ (-4081807181/5000000000)) ∧ ((5775413451/10000000000) ≤ Real.sin (5173/2048) ∧ Real.sin (5173/2048) ≤ (1443853363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1338511/8388608) ≤ (((28:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (141/256) 141 256 (1338511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (678025/4194304) :=
  rpow_hi 28 (by norm_num) (35/64) 140 256 (678025/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1240095701/1250000000) ≤ Real.cos (193/64) ∧ Real.cos (193/64) ≤ (-9920765607/10000000000)) ∧ ((251269557/2000000000) ≤ Real.sin (193/64) ∧ Real.sin (193/64) ≤ (628173893/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1312889/8388608) ≤ (((29:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (141/256) 141 256 (1312889/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1330275/8388608) :=
  rpow_hi 29 (by norm_num) (35/64) 140 256 (1330275/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 142 256 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((2:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (11452975/16777216) :=
  rpow_hi 2 (by norm_num) (141/256) 141 256 (11452975/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 142 256 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((3:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2290185/4194304) :=
  rpow_hi 3 (by norm_num) (141/256) 141 256 (2290185/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 142 256 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((4:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3909189/8388608) :=
  rpow_hi 4 (by norm_num) (141/256) 141 256 (3909189/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 142 256 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((5:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6914177/16777216) :=
  rpow_hi 5 (by norm_num) (141/256) 141 256 (6914177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 142 256 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((6:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6253583/16777216) :=
  rpow_hi 6 (by norm_num) (141/256) 141 256 (6253583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 142 256 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((7:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (5744549/16777216) :=
  rpow_hi 7 (by norm_num) (141/256) 141 256 (5744549/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 142 256 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((8:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1334305/4194304) :=
  rpow_hi 8 (by norm_num) (141/256) 141 256 (1334305/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 142 256 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((9:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1250493/4194304) :=
  rpow_hi 9 (by norm_num) (141/256) 141 256 (1250493/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 142 256 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((10:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2359983/8388608) :=
  rpow_hi 10 (by norm_num) (141/256) 141 256 (2359983/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 142 256 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((11:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2239291/8388608) :=
  rpow_hi 11 (by norm_num) (141/256) 141 256 (2239291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 142 256 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((12:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1067253/4194304) :=
  rpow_hi 12 (by norm_num) (141/256) 141 256 (1067253/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 142 256 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((13:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (127653/524288) :=
  rpow_hi 13 (by norm_num) (141/256) 141 256 (127653/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 142 256 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((14:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3921519/16777216) :=
  rpow_hi 14 (by norm_num) (141/256) 141 256 (3921519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 142 256 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((15:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3775297/16777216) :=
  rpow_hi 15 (by norm_num) (141/256) 141 256 (3775297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 142 256 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((16:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (56929/262144) :=
  rpow_hi 16 (by norm_num) (141/256) 141 256 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 142 256 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((17:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1761903/8388608) :=
  rpow_hi 17 (by norm_num) (141/256) 141 256 (1761903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 142 256 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((18:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3414599/16777216) :=
  rpow_hi 18 (by norm_num) (141/256) 141 256 (3414599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 142 256 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((19:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1657207/8388608) :=
  rpow_hi 19 (by norm_num) (141/256) 141 256 (1657207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 142 256 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((20:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3222087/16777216) :=
  rpow_hi 20 (by norm_num) (141/256) 141 256 (3222087/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 142 256 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((21:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1568327/8388608) :=
  rpow_hi 21 (by norm_num) (141/256) 141 256 (1568327/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (71/128) 142 256 (3020609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((22:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3057307/16777216) :=
  rpow_hi 22 (by norm_num) (141/256) 141 256 (3057307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (71/128) 142 256 (2947041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((23:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2983363/16777216) :=
  rpow_hi 23 (by norm_num) (141/256) 141 256 (2983363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (71/128) 142 256 (719571/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((24:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2914243/16777216) :=
  rpow_hi 24 (by norm_num) (141/256) 141 256 (2914243/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (71/128) 142 256 (1406921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((25:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2849451/16777216) :=
  rpow_hi 25 (by norm_num) (141/256) 141 256 (2849451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (71/128) 142 256 (2753287/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((26:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2788557/16777216) :=
  rpow_hi 26 (by norm_num) (141/256) 141 256 (2788557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (337031/2097152) ≤ (((27:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (71/128) 142 256 (337031/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((27:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1365595/8388608) :=
  rpow_hi 27 (by norm_num) (141/256) 141 256 (1365595/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (2642403/16777216) ≤ (((28:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (71/128) 142 256 (2642403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((28:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2677027/16777216) :=
  rpow_hi 28 (by norm_num) (141/256) 141 256 (2677027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (1295733/8388608) ≤ (((29:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (71/128) 142 256 (1295733/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((29:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2625783/16777216) :=
  rpow_hi 29 (by norm_num) (141/256) 141 256 (2625783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-4850533659/5000000000) ≤ Real.cos (867/256) ∧ Real.cos (867/256) ≤ (-9701067317/10000000000)) ∧ ((-2426786537/10000000000) ≤ Real.sin (867/256) ∧ Real.sin (867/256) ≤ (-303348317/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (143/256) 143 256 (11391117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 142 256 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-9279854037/10000000000) ≤ Real.cos (1413/512) ∧ Real.cos (1413/512) ≤ (-2319963509/2500000000)) ∧ ((1863082731/5000000000) ≤ Real.sin (1413/512) ∧ Real.sin (1413/512) ≤ (3726165463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (143/256) 143 256 (4541223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 142 256 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((4411112657/5000000000) ≤ Real.cos (251/512) ∧ Real.cos (251/512) ≤ (1764445063/2000000000)) ∧ ((14713521/31250000) ≤ Real.sin (251/512) ∧ Real.sin (251/512) ≤ (4708326721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (143/256) 143 256 (3867077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 142 256 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-2238536619/2500000000) ≤ Real.cos (7379/2048) ∧ Real.cos (7379/2048) ≤ (-358165859/400000000)) ∧ ((-2226166037/5000000000) ≤ Real.sin (7379/2048) ∧ Real.sin (7379/2048) ≤ (-4452332073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (143/256) 143 256 (6827779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 142 256 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((9906709689/10000000000) ≤ Real.cos (3147/512) ∧ Real.cos (3147/512) ≤ (990670969/1000000000)) ∧ ((-272551143/2000000000) ≤ Real.sin (3147/512) ∧ Real.sin (3147/512) ≤ (-681377857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (143/256) 143 256 (3083325/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 142 256 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-535674197/1250000000) ≤ Real.cos (1031/512) ∧ Real.cos (1031/512) ≤ (-171415743/400000000)) ∧ ((2258807787/2500000000) ≤ Real.sin (1031/512) ∧ Real.sin (1031/512) ≤ (9035231149/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (143/256) 143 256 (5657873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 142 256 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-148383291/200000000) ≤ Real.cos (7939/2048) ∧ Real.cos (7939/2048) ≤ (-7419164549/10000000000)) ∧ ((-6704923369/10000000000) ≤ Real.sin (7939/2048) ∧ Real.sin (7939/2048) ≤ (-838115421/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (143/256) 143 256 (5251209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 142 256 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((112914283/156250000) ≤ Real.cos (11305/2048) ∧ Real.cos (11305/2048) ≤ (7226514113/10000000000)) ∧ ((-276485063/400000000) ≤ Real.sin (11305/2048) ∧ Real.sin (11305/2048) ≤ (-3456063287/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (143/256) 143 256 (4916837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 142 256 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((950763437/1250000000) ≤ Real.cos (1447/2048) ∧ Real.cos (1447/2048) ≤ (7606107497/10000000000)) ∧ ((1623020501/2500000000) ≤ Real.sin (1447/2048) ∧ Real.sin (1447/2048) ≤ (1298416401/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (143/256) 143 256 (4635813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 142 256 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-4487235343/10000000000) ≤ Real.cos (2085/1024) ∧ Real.cos (2085/1024) ≤ (-2243617671/5000000000)) ∧ ((8936706271/10000000000) ≤ Real.sin (2085/1024) ∧ Real.sin (2085/1024) ≤ (279272071/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (143/256) 143 256 (4395459/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 142 256 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (143/256) 143 256 (2093465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 142 256 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-677691429/2000000000) ≤ Real.cos (8943/2048) ∧ Real.cos (8943/2048) ≤ (-423557143/1250000000)) ∧ ((-9408419537/10000000000) ≤ Real.sin (8943/2048) ∧ Real.sin (8943/2048) ≤ (-588026221/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (143/256) 143 256 (2001925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 142 256 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((3174973443/5000000000) ≤ Real.cos (2765/512) ∧ Real.cos (2765/512) ≤ (6349946887/10000000000)) ∧ ((-3862582509/5000000000) ≤ Real.sin (2765/512) ∧ Real.sin (2765/512) ≤ (-7725165017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (143/256) 143 256 (1920745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 142 256 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (143/256) 143 256 (3696259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 142 256 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((5570387673/10000000000) ≤ Real.cos (2007/2048) ∧ Real.cos (2007/2048) ≤ (2785193837/5000000000)) ∧ ((8304864909/10000000000) ≤ Real.sin (2007/2048) ∧ Real.sin (2007/2048) ≤ (830486491/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (143/256) 143 256 (3565379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 142 256 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-504272639/2000000000) ≤ Real.cos (3739/2048) ∧ Real.cos (3739/2048) ≤ (-1260681597/5000000000)) ∧ ((9676917259/10000000000) ≤ Real.sin (3739/2048) ∧ Real.sin (3739/2048) ≤ (483845863/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (143/256) 143 256 (861665/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 142 256 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-2171352089/2500000000) ≤ Real.cos (1343/512) ∧ Real.cos (1343/512) ≤ (-1737081671/2000000000)) ∧ ((1239044029/2500000000) ≤ Real.sin (1343/512) ∧ Real.sin (1343/512) ≤ (4956176117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (143/256) 143 256 (3338353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 142 256 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-194463273/200000000) ≤ Real.cos (6917/2048) ∧ Real.cos (6917/2048) ≤ (-9723163649/10000000000)) ∧ ((-2336683257/10000000000) ≤ Real.sin (6917/2048) ∧ Real.sin (6917/2048) ≤ (-292085407/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (143/256) 143 256 (809759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 142 256 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((-1450811591/2500000000) ≤ Real.cos (8383/2048) ∧ Real.cos (8383/2048) ≤ (-5803246363/10000000000)) ∧ ((-254495387/312500000) ≤ Real.sin (8383/2048) ∧ Real.sin (8383/2048) ≤ (-8143852383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (143/256) 143 256 (786887/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((20:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1592301/8388608) :=
  rpow_hi 20 (by norm_num) (71/128) 142 256 (1592301/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((122995941/2000000000) ≤ Real.cos (9777/2048) ∧ Real.cos (9777/2048) ≤ (307489853/5000000000)) ∧ ((-1996214417/2000000000) ≤ Real.sin (9777/2048) ∧ Real.sin (9777/2048) ≤ (-2495268021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (143/256) 143 256 (3062923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((21:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (774893/4194304) :=
  rpow_hi 21 (by norm_num) (71/128) 142 256 (774893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((6521845059/10000000000) ≤ Real.cos (5553/1024) ∧ Real.cos (5553/1024) ≤ (326092253/500000000)) ∧ ((-7580602683/10000000000) ≤ Real.sin (5553/1024) ∧ Real.sin (5553/1024) ≤ (-3790301341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (143/256) 143 256 (746089/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((22:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1510307/8388608) :=
  rpow_hi 22 (by norm_num) (71/128) 142 256 (1510307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((4856432379/5000000000) ≤ Real.cos (1547/256) ∧ Real.cos (1547/256) ≤ (9712864759/10000000000)) ∧ ((-2379129711/10000000000) ≤ Real.sin (1547/256) ∧ Real.sin (1547/256) ≤ (-237912971/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (143/256) 143 256 (2911165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((23:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1473523/8388608) :=
  rpow_hi 23 (by norm_num) (71/128) 142 256 (1473523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((93816141/100000000) ≤ Real.cos (181/512) ∧ Real.cos (181/512) ≤ (9381614101/10000000000)) ∧ ((1730990819/5000000000) ≤ Real.sin (181/512) ∧ Real.sin (181/512) ≤ (3461981639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (143/256) 143 256 (2842773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((24:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2878289/16777216) :=
  rpow_hi 24 (by norm_num) (71/128) 142 256 (2878289/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 144 256 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((2:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (5695561/8388608) :=
  rpow_hi 2 (by norm_num) (143/256) 143 256 (5695561/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 144 256 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((3:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (9082451/16777216) :=
  rpow_hi 3 (by norm_num) (143/256) 143 256 (9082451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 144 256 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((4:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (7734159/16777216) :=
  rpow_hi 4 (by norm_num) (143/256) 143 256 (7734159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 144 256 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((5:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (853473/2097152) :=
  rpow_hi 5 (by norm_num) (143/256) 143 256 (853473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 144 256 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((6:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (6166655/16777216) :=
  rpow_hi 6 (by norm_num) (143/256) 143 256 (6166655/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 144 256 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((7:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2828939/8388608) :=
  rpow_hi 7 (by norm_num) (143/256) 143 256 (2828939/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 144 256 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((8:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2625607/8388608) :=
  rpow_hi 8 (by norm_num) (143/256) 143 256 (2625607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 144 256 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((9:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2458421/8388608) :=
  rpow_hi 9 (by norm_num) (143/256) 143 256 (2458421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 144 256 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((10:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2317909/8388608) :=
  rpow_hi 10 (by norm_num) (143/256) 143 256 (2317909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 144 256 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((11:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (549433/2097152) :=
  rpow_hi 11 (by norm_num) (143/256) 143 256 (549433/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 144 256 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((12:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4186935/16777216) :=
  rpow_hi 12 (by norm_num) (143/256) 143 256 (4186935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 144 256 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((13:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4003855/16777216) :=
  rpow_hi 13 (by norm_num) (143/256) 143 256 (4003855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 144 256 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((14:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3841495/16777216) :=
  rpow_hi 14 (by norm_num) (143/256) 143 256 (3841495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 144 256 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((15:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (462033/2097152) :=
  rpow_hi 15 (by norm_num) (143/256) 143 256 (462033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 144 256 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((16:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (445673/2097152) :=
  rpow_hi 16 (by norm_num) (143/256) 143 256 (445673/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 144 256 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((17:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3446665/16777216) :=
  rpow_hi 17 (by norm_num) (143/256) 143 256 (3446665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 144 256 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((18:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1669179/8388608) :=
  rpow_hi 18 (by norm_num) (143/256) 143 256 (1669179/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 144 256 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((19:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3239041/16777216) :=
  rpow_hi 19 (by norm_num) (143/256) 143 256 (3239041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 144 256 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((20:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3147553/16777216) :=
  rpow_hi 20 (by norm_num) (143/256) 143 256 (3147553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (9/16) 144 256 (3026713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((21:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (191433/1048576) :=
  rpow_hi 21 (by norm_num) (143/256) 143 256 (191433/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 22 (by norm_num) (9/16) 144 256 (1474269/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((22:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2984361/16777216) :=
  rpow_hi 22 (by norm_num) (143/256) 143 256 (2984361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 23 (by norm_num) (9/16) 144 256 (2875727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((23:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1455585/8388608) :=
  rpow_hi 23 (by norm_num) (143/256) 143 256 (1455585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (143/256) 143 256 (2778683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((25:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2813847/16777216) :=
  rpow_hi 25 (by norm_num) (71/128) 142 256 (2813847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (679617/4194304) ≤ (((26:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (143/256) 143 256 (679617/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((26:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (688323/4194304) :=
  rpow_hi 26 (by norm_num) (71/128) 142 256 (688323/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (1330879/8388608) ≤ (((27:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (143/256) 143 256 (1330879/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((27:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2696253/16777216) :=
  rpow_hi 27 (by norm_num) (71/128) 142 256 (2696253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (2608231/16777216) ≤ (((28:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (143/256) 143 256 (2608231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((28:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (330301/2097152) :=
  rpow_hi 28 (by norm_num) (71/128) 142 256 (330301/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 24 (by norm_num) (9/16) 144 256 (701925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((24:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1421389/8388608) :=
  rpow_hi 24 (by norm_num) (143/256) 143 256 (1421389/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 25 (by norm_num) (9/16) 144 256 (2743963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((25:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (43417/262144) :=
  rpow_hi 25 (by norm_num) (143/256) 143 256 (43417/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 26 (by norm_num) (9/16) 144 256 (2684089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((26:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2718473/16777216) :=
  rpow_hi 26 (by norm_num) (143/256) 143 256 (2718473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt267 : ((-968181219/1000000000) ≤ Real.cos (869/256) ∧ Real.cos (869/256) ≤ (-9681812189/10000000000)) ∧ ((-156406331/625000000) ≤ Real.sin (869/256) ∧ Real.sin (869/256) ≤ (-500500259/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-932640979/1000000000) ≤ Real.cos (2839/1024) ∧ Real.cos (2839/1024) ≤ (-9326409789/10000000000)) ∧ ((3608057709/10000000000) ≤ Real.sin (2839/1024) ∧ Real.sin (2839/1024) ≤ (360805771/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((546723987/625000000) ≤ Real.cos (259/512) ∧ Real.cos (259/512) ≤ (8747583793/10000000000)) ∧ ((2422796823/5000000000) ≤ Real.sin (259/512) ∧ Real.sin (259/512) ≤ (4845593647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-221749957/250000000) ≤ Real.cos (7417/2048) ∧ Real.cos (7417/2048) ≤ (-8869998279/10000000000)) ∧ ((-18037881/39062500) ≤ Real.sin (7417/2048) ∧ Real.sin (7417/2048) ≤ (-923539507/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((9932571707/10000000000) ≤ Real.cos (6315/1024) ∧ Real.cos (6315/1024) ≤ (2483142927/2500000000)) ∧ ((-579659227/5000000000) ≤ Real.sin (6315/1024) ∧ Real.sin (6315/1024) ≤ (-1159318453/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-3628317951/5000000000) ≤ Real.cos (1997/512) ∧ Real.cos (1997/512) ≤ (-7256635901/10000000000)) ∧ ((-6880496741/10000000000) ≤ Real.sin (1997/512) ∧ Real.sin (1997/512) ≤ (-344024837/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((7396383913/10000000000) ≤ Real.cos (2839/512) ∧ Real.cos (2839/512) ≤ (3698191957/5000000000)) ∧ ((-6730044949/10000000000) ≤ Real.sin (2839/512) ∧ Real.sin (2839/512) ≤ (-1682511237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-4734192077/10000000000) ≤ Real.cos (4227/2048) ∧ Real.cos (4227/2048) ≤ (-1183548019/2500000000)) ∧ ((8808372459/10000000000) ≤ Real.sin (4227/2048) ∧ Real.sin (4227/2048) ≤ (440418623/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-4953003273/5000000000) ≤ Real.cos (6715/2048) ∧ Real.cos (6715/2048) ≤ (-1981201309/2000000000)) ∧ ((-1367857569/10000000000) ≤ Real.sin (6715/2048) ∧ Real.sin (6715/2048) ≤ (-42745549/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-3111405219/10000000000) ≤ Real.cos (9003/2048) ∧ Real.cos (9003/2048) ≤ (-1555702609/5000000000)) ∧ ((-380145567/400000000) ≤ Real.sin (9003/2048) ∧ Real.sin (9003/2048) ≤ (-4751819587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((1316173777/2000000000) ≤ Real.cos (5561/1024) ∧ Real.cos (5561/1024) ≤ (3290434443/5000000000)) ∧ ((-3764709973/5000000000) ≤ Real.sin (5561/1024) ∧ Real.sin (5561/1024) ≤ (-1505883989/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((2484658877/2500000000) ≤ Real.cos (227/2048) ∧ Real.cos (227/2048) ≤ (9938635509/10000000000)) ∧ ((553065149/5000000000) ≤ Real.sin (227/2048) ∧ Real.sin (227/2048) ≤ (1106130299/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((331244027/625000000) ≤ Real.cos (2073/2048) ∧ Real.cos (2073/2048) ≤ (5299904433/10000000000)) ∧ ((530002259/625000000) ≤ Real.sin (2073/2048) ∧ Real.sin (2073/2048) ≤ (1696007229/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((-113461457/400000000) ≤ Real.cos (1903/1024) ∧ Real.cos (1903/1024) ≤ (-354567053/1250000000)) ∧ ((9589268017/10000000000) ≤ Real.sin (1903/1024) ∧ Real.sin (1903/1024) ≤ (4794634009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((-4423714163/5000000000) ≤ Real.cos (5441/2048) ∧ Real.cos (5441/2048) ≤ (-353897133/400000000)) ∧ ((4660795213/10000000000) ≤ Real.sin (5441/2048) ∧ Real.sin (5441/2048) ≤ (2330397607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((-9637633101/10000000000) ≤ Real.cos (6987/2048) ∧ Real.cos (6987/2048) ≤ (-96376331/100000000)) ∧ ((-166724279/625000000) ≤ Real.sin (6987/2048) ∧ Real.sin (6987/2048) ≤ (-2667588463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-1104311347/2000000000) ≤ Real.cos (8453/2048) ∧ Real.cos (8453/2048) ≤ (-2760778367/5000000000)) ∧ ((-8337410343/10000000000) ≤ Real.sin (8453/2048) ∧ Real.sin (8453/2048) ≤ (-4168705171/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((480282183/5000000000) ≤ Real.cos (1231/256) ∧ Real.cos (1231/256) ≤ (960564367/10000000000)) ∧ ((-9953758893/10000000000) ≤ Real.sin (1231/256) ∧ Real.sin (1231/256) ≤ (-2488439723/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt286 : ((1696963051/2500000000) ≤ Real.cos (11179/2048) ∧ Real.cos (11179/2048) ≤ (1357570441/2000000000)) ∧ ((-1835842151/2500000000) ≤ Real.sin (11179/2048) ∧ Real.sin (11179/2048) ≤ (-7343368603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt287 : ((-373617303/400000000) ≤ Real.cos (2843/1024) ∧ Real.cos (2843/1024) ≤ (-4670216287/5000000000)) ∧ ((1785799493/5000000000) ≤ Real.sin (2843/1024) ∧ Real.sin (2843/1024) ≤ (3571598987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt288 : ((4361909741/5000000000) ≤ Real.cos (523/1024) ∧ Real.cos (523/1024) ≤ (8723819483/10000000000)) ∧ ((1222062131/2500000000) ≤ Real.sin (523/1024) ∧ Real.sin (523/1024) ≤ (195529941/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((-8845068369/10000000000) ≤ Real.cos (1857/512) ∧ Real.cos (1857/512) ≤ (-552816773/625000000)) ∧ ((-1166318073/2500000000) ≤ Real.sin (1857/512) ∧ Real.sin (1857/512) ≤ (-4665272291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((4969597023/5000000000) ≤ Real.cos (6321/1024) ∧ Real.cos (6321/1024) ≤ (9939194047/10000000000)) ∧ ((-1101100223/10000000000) ≤ Real.sin (6321/1024) ∧ Real.sin (6321/1024) ≤ (-550550111/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-45438717/100000000) ≤ Real.cos (4183/2048) ∧ Real.cos (4183/2048) ≤ (-4543871699/10000000000)) ∧ ((8908042993/10000000000) ≤ Real.sin (4183/2048) ∧ Real.sin (4183/2048) ≤ (4454021497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((-1801511863/2500000000) ≤ Real.cos (8003/2048) ∧ Real.cos (8003/2048) ≤ (-7206047451/10000000000)) ∧ ((-3466730453/5000000000) ≤ Real.sin (8003/2048) ∧ Real.sin (8003/2048) ≤ (-1386692181/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((232671169/312500000) ≤ Real.cos (11371/2048) ∧ Real.cos (11371/2048) ≤ (7445477409/10000000000)) ∧ ((-3337846093/5000000000) ≤ Real.sin (11371/2048) ∧ Real.sin (11371/2048) ≤ (-1335138437/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((59038487/80000000) ≤ Real.cos (1517/2048) ∧ Real.cos (1517/2048) ≤ (1844952719/2500000000)) ∧ ((843526743/1250000000) ≤ Real.sin (1517/2048) ∧ Real.sin (1517/2048) ≤ (1349642789/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((-600357789/1250000000) ≤ Real.cos (4243/2048) ∧ Real.cos (4243/2048) ≤ (-4802862311/10000000000)) ∧ ((175422363/200000000) ≤ Real.sin (4243/2048) ∧ Real.sin (4243/2048) ≤ (8771118151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((-9895017961/10000000000) ≤ Real.cos (6731/2048) ∧ Real.cos (6731/2048) ≤ (-247375449/250000000)) ∧ ((-722602857/5000000000) ≤ Real.sin (6731/2048) ∧ Real.sin (6731/2048) ≤ (-1445205713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((-1513879021/5000000000) ≤ Real.cos (9021/2048) ∧ Real.cos (9021/2048) ≤ (-3027758041/10000000000)) ∧ ((-4765309047/5000000000) ≤ Real.sin (9021/2048) ∧ Real.sin (9021/2048) ≤ (-9530618093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((6646790399/10000000000) ≤ Real.cos (2785/512) ∧ Real.cos (2785/512) ≤ (1038561/1562500)) ∧ ((-747129021/1000000000) ≤ Real.sin (2785/512) ∧ Real.sin (2785/512) ≤ (-7471290209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((4963973001/5000000000) ≤ Real.cos (123/1024) ∧ Real.cos (123/1024) ≤ (9927946003/10000000000)) ∧ ((149785689/1250000000) ≤ Real.sin (123/1024) ∧ Real.sin (123/1024) ≤ (1198285513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt300 : ((2612584561/5000000000) ≤ Real.cos (2091/2048) ∧ Real.cos (2091/2048) ≤ (5225169123/10000000000)) ∧ ((4263144603/5000000000) ≤ Real.sin (2091/2048) ∧ Real.sin (2091/2048) ≤ (8526289207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt301 : ((-2925376017/10000000000) ≤ Real.cos (3825/2048) ∧ Real.cos (3825/2048) ≤ (-182836001/625000000)) ∧ ((2390635051/2500000000) ≤ Real.sin (3825/2048) ∧ Real.sin (3825/2048) ≤ (1912508041/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt302 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt303 : ((-9612470573/10000000000) ≤ Real.cos (3503/1024) ∧ Real.cos (3503/1024) ≤ (-2403117643/2500000000)) ∧ ((-2756884019/10000000000) ≤ Real.sin (3503/1024) ∧ Real.sin (3503/1024) ≤ (-1378442009/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt304 : ((-5435776937/10000000000) ≤ Real.cos (4237/1024) ∧ Real.cos (4237/1024) ≤ (-679472117/1250000000)) ∧ ((-2098397143/2500000000) ≤ Real.sin (4237/1024) ∧ Real.sin (4237/1024) ≤ (-8393588571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt305 : ((1062576991/10000000000) ≤ Real.cos (9869/2048) ∧ Real.cos (9869/2048) ≤ (33205531/312500000)) ∧ ((-2485846563/2500000000) ≤ Real.sin (9869/2048) ∧ Real.sin (9869/2048) ≤ (-9943386251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt306 : ((1372558451/2000000000) ≤ Real.cos (175/32) ∧ Real.cos (175/32) ≤ (107231129/156250000)) ∧ ((-7273381777/10000000000) ≤ Real.sin (175/32) ∧ Real.sin (175/32) ≤ (-454586361/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt307 : ((9812737359/10000000000) ≤ Real.cos (12471/2048) ∧ Real.cos (12471/2048) ≤ (122659217/125000000)) ∧ ((-1926184183/10000000000) ≤ Real.sin (12471/2048) ∧ Real.sin (12471/2048) ≤ (-963092091/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6637000009/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1652778413/2500000000) := imul_px (-6637000009/10000000000) (-1652778413/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-426471067/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-835094953/5000000000) := imul_px (-426471067/2500000000) (-835094953/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3362999991/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (847221587/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-426471067/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-835094953/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2555490773/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5074420721/10000000000) := imul_px (-2555490773/5000000000) (-5074420721/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1978770419/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (101234737/500000000) := imul_nn (1978770419/10000000000) (101234737/500000000) hp3 hs3 (by norm_num)
  have hS3 : (-349596311/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1685534373/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (272886151/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (177252417/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2040624579/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (82492231/200000000) := imul_nn (2040624579/5000000000) (82492231/200000000) hp4 hc4 (by norm_num)
  have hi4 : (88434287/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (565424759/2500000000) := imul_nn (88434287/400000000) (565424759/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2333267603/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2439077177/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1241871663/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (261620387/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-925920087/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3659940313/10000000000) := imul_px (-925920087/2500000000) (-3659940313/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1906405537/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-185434427/1000000000) := imul_px (-1906405537/10000000000) (-185434427/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-274082549/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-38151973/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (577337789/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1904649/25000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (739097669/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1863570307/5000000000) := imul_nn (739097669/2000000000) (1863570307/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-245151999/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-442406833/10000000000) := imul_px (-245151999/5000000000) (-442406833/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (5812689/25000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1253138739/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (87033791/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (319452767/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2464127/16000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-743757667/5000000000) := imul_px (-2464127/16000000) (-743757667/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (612794439/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (776905609/2500000000) := imul_nn (612794439/2000000000) (776905609/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (31399849/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (31836317/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1575502993/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3427075203/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-473051637/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-578866953/2500000000) := imul_px (-473051637/2000000000) (-578866953/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-137457513/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-537133497/2500000000) := imul_px (-137457513/625000000) (-537133497/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-39506549/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-324176417/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (475842889/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (255708243/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (542136811/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1108653217/5000000000) := imul_nn (542136811/2500000000) (1108653217/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2063708079/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1007008871/5000000000) := imul_px (-2063708079/10000000000) (-1007008871/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (147071321/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (460300383/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1112022301/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-735476527/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2097638721/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1072704041/5000000000) := imul_nn (2097638721/10000000000) (1072704041/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (921181721/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (472934433/2500000000) := imul_nn (921181721/5000000000) (472934433/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (537184801/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (191625553/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (730341141/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (231252241/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-253148807/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-303988457/2500000000) := imul_px (-253148807/2000000000) (-303988457/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2356615871/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2398862117/10000000000) := imul_nn (2356615871/10000000000) (2398862117/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (142017997/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (92502751/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (771739253/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1777561661/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-25521287/100000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-315261007/1250000000) := imul_px (-25521287/100000000) (-315261007/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-34047497/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-294858893/10000000000) := imul_px (-34047497/1000000000) (-294858893/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-113194873/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-168008259/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1373241021/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3260264429/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-407436197/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-766972009/10000000000) := imul_px (-407436197/5000000000) (-766972009/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-466837599/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-11486277/50000000) := imul_px (-466837599/2000000000) (-11486277/50000000) hp13 hs13 (by norm_num)
  have hS13 : (-486705281/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-287801009/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (412294047/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (963009029/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1499908357/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1547401861/10000000000) := imul_nn (1499908357/10000000000) (1547401861/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-905669097/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1765802353/10000000000) := imul_px (-905669097/5000000000) (-1765802353/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-446912767/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6774801/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1399044147/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-200698331/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (559364053/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2265349001/10000000000) := imul_nn (559364053/2500000000) (2265349001/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (199177699/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (9686621/400000000) := imul_nn (199177699/10000000000) (9686621/400000000) hp15 hs15 (by norm_num)
  have hS15 : (358108689/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2373745817/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-74991653/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-560627799/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (289730283/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1206084381/10000000000) := imul_nn (289730283/2500000000) (1206084381/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (7088299/39062500) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (928332167/5000000000) := imul_nn (7088299/39062500) (928332167/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2949464577/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1789915099/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (38421131/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (259207307/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-74263523/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-34297917/625000000) := imul_px (-74263523/1250000000) (-34297917/625000000) hp17 hc17 (by norm_num)
  have hi17 : (2016497043/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2050052243/10000000000) := imul_nn (2016497043/10000000000) (2050052243/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2355356393/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1515531763/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2631235139/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1673044389/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1816437799/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-27766489/156250000) := imul_px (-1816437799/10000000000) (-27766489/156250000) hp18 hc18 (by norm_num)
  have hi18 : (957498941/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (501727089/5000000000) := imul_nn (957498941/10000000000) (501727089/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (269459297/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (125400823/1000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (5607397/15625000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1087385739/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1938535499/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-476620829/2500000000) := imul_px (-1938535499/10000000000) (-476620829/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-16368289/312500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-480276819/10000000000) := imul_px (-16368289/312500000) (-480276819/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-279923381/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-326237543/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (95779651/312500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3869266137/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1112383039/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1068029901/10000000000) := imul_px (-1112383039/10000000000) (-1068029901/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-5046913/31250000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-39367731/250000000) := imul_px (-5046913/31250000) (-39367731/250000000) hp20 hs20 (by norm_num)
  have hS20 : (-313999993/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1720504987/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (45310521/312500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2294556897/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (33309349/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (173420743/10000000000) := imul_nn (33309349/2500000000) (173420743/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1887246843/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-29089353/156250000) := imul_px (-1887246843/10000000000) (-29089353/156250000) hp21 hs21 (by norm_num)
  have hS21 : (-594690637/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-386771061/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-437310171/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (86567661/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (35333706284328130763/819200000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2848197/524288) (2859067/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11147/2048) (5435/524288) (by norm_num) hx22
  have hc22r : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42184393/62500000) := cos_encl2 _ (11147/2048) (isub (412169683/625000000) (42184393/62500000) (imul_nn (6671929647/10000000000) (6672288161/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-77214719/10000000000) (77214719/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3689479997/5000000000) := sin_encl2 _ (11147/2048) (iadd (-1879423991/2500000000) (-3689479997/5000000000) (imul_py (-744852809/1000000000) (-1862031967/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-34583937/5000000000) (34583937/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (42184393/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3689479997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (600875471/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (622450477/5000000000) := imul_nn (600875471/5000000000) (622450477/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1386589063/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1344663449/10000000000) := imul_px (-1386589063/10000000000) (-1344663449/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-588505803/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-30218329/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-911949617/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-113978143/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (17920917191137661393/409600000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6347159/1048576) (6368873/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6209/1024) (10857/1048576) (by norm_num) hx23
  have hc23r : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4891087921/5000000000) := cos_encl2 _ (6209/1024) (isub (9736520381/10000000000) (4891087921/5000000000) (imul_nn (4879543269/5000000000) (1951921937/2000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-22566157/10000000000) (22566157/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2078285549/10000000000) := sin_encl2 _ (6209/1024) (iadd (-570126299/2500000000) (-2078285549/10000000000) (imul_py (-1089726893/5000000000) (-2179336959/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-10105141/1000000000) (10105141/1000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4891087921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2078285549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1731367467/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1760925243/10000000000) := imul_nn (1731367467/10000000000) (1760925243/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-2565763/62500000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-4619561/125000000) := imul_px (-2565763/62500000) (-4619561/125000000) hp23 hs23 (by norm_num)
  have hS23 : (554355861/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1458741953/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1117210657/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-160173753/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2950647/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (36328333334696568431/819200000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (50491/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (767/2048) (1403/131072) (by norm_num) hx24
  have hc24r : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168252609/1250000000) := cos_encl2 _ (767/2048) (isub (9267173053/10000000000) (1168252609/1250000000) (imul_nn (74450643/80000000) (186137271/200000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-19578661/5000000000) (19578661/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878901203/5000000000) := sin_encl2 _ (767/2048) (iadd (444793843/1250000000) (1878901203/5000000000) (imul_nn (3657971789/10000000000) (3658181361/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-19924209/2000000000) (19924209/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1168252609/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1878901203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (402431903/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (102731617/625000000) := imul_nn (402431903/2500000000) (102731617/625000000) hp24 hc24 (by norm_num)
  have hi24 : (61809307/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (330446613/5000000000) := imul_nn (61809307/1000000000) (330446613/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2164083473/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (124097913/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-404082061/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-310248399/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2885505/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (4599371194257200417/102400000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (4599371194257200417/102400000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (978353/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1933/2048) (11343/1048576) (by norm_num) hx25
  have hc25r : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5954367267/10000000000) := cos_encl2 _ (1933/2048) (isub (577881869/1000000000) (5954367267/10000000000) (imul_nn (5866421347/10000000000) (586676461/1000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-87602657/10000000000) (87602657/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8161678077/10000000000) := sin_encl2 _ (1933/2048) (iadd (8034276473/10000000000) (8161678077/10000000000) (imul_nn (8097740363/10000000000) (8098214187/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6346389/1000000000) (6346389/1000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5954367267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8161678077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (490737909/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (1024088653/10000000000) := imul_nn (490737909/5000000000) (1024088653/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (170567907/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (175465367/1250000000) := imul_nn (170567907/1250000000) (175465367/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (3145559291/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2063268239/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-62946247/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (391613069/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2824273/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (37243301526112758447/819200000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (93152238118597895171/2048000000000000000) := imul_nn (37243301526112758447/819200000000000000) (93152238118597895171/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1552639/1048576) (1575681/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3055/2048) (11521/1048576) (by norm_num) hx26
  have hc26r : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (899675869/10000000000) := cos_encl2 _ (3055/2048) (isub (340284791/5000000000) (899675869/10000000000) (imul_nn (395049439/5000000000) (790146573/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-6845581/625000000) (6845581/625000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2494354027/2500000000) := sin_encl2 _ (3055/2048) (iadd (77808213/78125000) (2494354027/2500000000) (imul_nn (2492033207/2500000000) (623045909/625000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-2170391/2500000000) (2170391/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (899675869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2494354027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (113117913/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (75725623/5000000000) := imul_nn (113117913/10000000000) (75725623/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (827683441/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (839798061/5000000000) := imul_nn (827683441/5000000000) (839798061/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (814669301/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1069496931/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (701790947/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (123141113/500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2731185/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (691645/4194304) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (4709338901910585313/102400000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (94231271835955502339/2048000000000000000) := imul_nn (4709338901910585313/102400000000000000) (94231271835955502339/2048000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (263069/131072) (265955/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4133/2048) (1443/131072) (by norm_num) hx27
  have hc27r : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2112766521/5000000000) := cos_encl2 _ (4133/2048) (isub (-22121601/50000000) (-2112766521/5000000000) (imul_py (-2162528837/5000000000) (-270299723/625000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-49631263/5000000000) (49631263/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4531963583/5000000000) := sin_encl2 _ (4133/2048) (iadd (8968149771/10000000000) (4531963583/5000000000) (imul_nn (9015765267/10000000000) (901631167/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5951937/1250000000) (5951937/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2112766521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4531963583/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-364787453/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-343940033/5000000000) := imul_px (-364787453/5000000000) (-343940033/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (291987373/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1494650819/10000000000) := imul_nn (291987373/2000000000) (1494650819/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (1264551149/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1795053829/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2863518759/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3957473079/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1338511/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (678025/4194304) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (19045214877900971599/409600000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (11908882393805623683/256000000000000000) := imul_nn (19045214877900971599/409600000000000000) (11908882393805623683/256000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2636963/1048576) (2660189/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5173/2048) (11613/1048576) (by norm_num) hx28
  have hc28r : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2024787721/2500000000) := cos_encl2 _ (5173/2048) (isub (-4113788591/5000000000) (-2024787721/2500000000) (imul_py (-8163614363/10000000000) (-8163113703/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-63962819/10000000000) (63962819/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1466456411/2500000000) := sin_encl2 _ (5173/2048) (iadd (710580883/1250000000) (1466456411/2500000000) (imul_nn (721882407/1250000000) (1443853363/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2825381/312500000) (2825381/312500000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2024787721/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1466456411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-332504691/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-129232437/1000000000) := imul_px (-332504691/2500000000) (-129232437/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (226764757/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (474116377/5000000000) := imul_nn (226764757/2500000000) (474116377/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (599541767/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (287222911/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3770577787/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4905705833/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1312889/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1330275/8388608) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (4811444829070571321/102400000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (770194840601352309/16384000000000000) := imul_nn (4811444829070571321/102400000000000000) (770194840601352309/16384000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (393801/131072) (396727/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (193/64) (1463/131072) (by norm_num) hx29
  have hc29r : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1981224901/2000000000) := cos_encl2 _ (193/64) (isub (-2483697179/2500000000) (-1981224901/2000000000) (imul_py (-1240095701/1250000000) (-9920147613/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-3505777/2500000000) (3505777/2500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (136708143/1000000000) := sin_encl2 _ (193/64) (iadd (1145535879/10000000000) (136708143/1000000000) (imul_nn (1256269523/10000000000) (628173893/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27683411/2500000000) (27683411/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1981224901/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (136708143/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1575470097/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-155039333/1000000000) := imul_px (-1575470097/10000000000) (-155039333/1000000000) hp29 hc29 (by norm_num)
  have hi29 : (5602693/312500000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (216793329/10000000000) := imul_nn (5602693/312500000) (216793329/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-376386563/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (373694979/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3949863963/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2561249581/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-13546443/400000000) (85275081/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (2204633543/400000000) (2860495577/400000000) hT hI29 (by norm_num)
  have e3 := icmul (-45688632813/10000000000) (-4496140657/1000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (9088544687/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (26721533017/10000000000) := iadd (9088544687/10000000000) (26721533017/10000000000) (iadd (21910871/4000000) (71682939587/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10509051/20000000) (2608474889/2500000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2321132433/10000000000) (-221794119/1250000000) hM hI29 (by norm_num)
  have f3 := icmul (162478097/312500000) (6287006541/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-9767179089/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (1511146577/2000000000) := isub (-9767179089/10000000000) (1511146577/2000000000) (isub (-870043137/2500000000) (12755031989/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (696465753/10000000000) (89235611/1250000000) hM hr29 (by norm_num)
  have u2 := imul_nn (2501733737/10000000000) (3026532261/10000000000) hT hi29 (by norm_num)
  have hY := iadd (319819949/1000000000) (3740417149/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4398854057/2000000000) (-10816983737/5000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-49117239/5000000000) (-80538711/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-10956865787/5000000000) (-5383933249/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951437151433/10000000000) (-1949558034539/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (13081741333/10000000000) (7089290619/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (302258177319/10000000000) (153721543913/5000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (234537537/10000000000) (307382183/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (37811589357/1250000000) (307750470009/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-558448269/2500000000) (-40563689/200000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-1057646391/250000000) (-3495288049/1000000000) hw hi29 (by norm_num)
  have hZI := isub (16359543707/5000000000) (4027767119/1000000000) g3 g4 (by norm_num)
  have hPR2 : (8087568051/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (3250846713/1250000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (43788311/400000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (18628339107/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8087568051/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (43788311/400000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (35/64) (141/256) (28591/2048) (1330275/8388608) (8087568051/10000000000) (43788311/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1654763507/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6593237681/10000000000) := imul_px (-1654763507/2500000000) (-6593237681/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1701271677/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-832836917/5000000000) := imul_px (-1701271677/10000000000) (-832836917/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (845236493/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3406762319/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1701271677/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-832836917/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp86 rp87 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5089094651/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5052691091/10000000000) := imul_px (-5089094651/10000000000) (-5052691091/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1970296949/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (403204867/2000000000) := imul_nn (1970296949/10000000000) (403204867/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1708148679/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-411482193/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (33628159/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (350350501/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4059208437/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (102558407/250000000) := imul_nn (4059208437/10000000000) (102558407/250000000) hp4 hc4 (by norm_num)
  have hi4 : (549729369/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2249484563/10000000000) := imul_nn (549729369/2500000000) (2249484563/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1175529879/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (614101877/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (616985687/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (324979383/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-147218763/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3637002999/10000000000) := imul_px (-147218763/400000000) (-3637002999/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-947228967/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-921361429/5000000000) := imul_px (-947228967/5000000000) (-921361429/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1329409317/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1180595491/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (286742407/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (378556103/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp92 rp93 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1834856957/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1850572527/5000000000) := imul_nn (1834856957/5000000000) (1850572527/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-486884291/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-439321237/10000000000) := imul_px (-486884291/10000000000) (-439321237/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2340304597/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2520549563/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (86600523/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (317790969/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1528417261/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1476251269/10000000000) := imul_px (-1528417261/10000000000) (-1476251269/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (760192641/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3084090241/10000000000) := imul_nn (760192641/2500000000) (3084090241/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (101485917/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (522149147/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3127371087/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (340188121/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-11730619/50000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-574183927/2500000000) := imul_px (-11730619/50000000) (-574183927/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2181528223/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-266394047/1250000000) := imul_px (-2181528223/10000000000) (-266394047/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-95889779/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-626218707/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (59115179/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (635364417/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp98 rp99 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2150014323/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (439671407/2000000000) := imul_nn (2150014323/10000000000) (439671407/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-255758919/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1996805467/10000000000) := imul_px (-255758919/1250000000) (-1996805467/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (615777859/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (945919621/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-137528561/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-726076633/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (32482129/156250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (531549459/2500000000) := imul_nn (32482129/156250000) (531549459/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1825866737/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1874798881/10000000000) := imul_nn (1825866737/10000000000) (1874798881/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (538926823/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3072117457/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (725638249/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (143590281/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp102 rp103 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-250788687/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1204617429/10000000000) := imul_px (-250788687/2000000000) (-1204617429/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1167322511/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (594124349/2500000000) := imul_nn (1167322511/5000000000) (594124349/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (36017267/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (466875007/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3060283271/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (881304911/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp104 rp105 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-505495251/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-624431261/2500000000) := imul_px (-505495251/2000000000) (-624431261/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-337186131/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-146005299/5000000000) := imul_px (-337186131/10000000000) (-146005299/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-43471423/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-78778127/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (136154857/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1616604523/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-403374307/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-75932593/1000000000) := imul_px (-403374307/5000000000) (-75932593/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1155458783/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-454870731/2000000000) := imul_px (-1155458783/5000000000) (-454870731/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1893534189/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-694775473/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (206089787/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (958855391/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp108 rp109 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (742262849/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (38288301/250000000) := imul_nn (742262849/5000000000) (38288301/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-896380749/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-436923189/2500000000) := imul_px (-896380749/5000000000) (-436923189/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-409008491/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (70990547/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-345145481/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-157767473/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp110 rp111 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2213912881/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2241511291/10000000000) := imul_nn (2213912881/10000000000) (2241511291/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (197081879/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (59904319/2500000000) := imul_nn (197081879/10000000000) (59904319/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (180490439/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (476698477/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-236700009/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-549220089/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp112 rp113 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (286609249/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1193092661/10000000000) := imul_nn (286609249/2500000000) (1193092661/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1795057253/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1836664687/10000000000) := imul_nn (1795057253/10000000000) (1836664687/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1475670693/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1788292523/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (76444651/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (643722299/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp114 rp115 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-1468923/25000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-542726783/10000000000) := imul_px (-1468923/25000000) (-542726783/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (997151439/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1013744287/5000000000) := imul_nn (997151439/5000000000) (1013744287/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1181886093/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3033858263/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1302930043/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (828733293/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp116 rp117 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-449011161/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-109819007/625000000) := imul_px (-449011161/2500000000) (-109819007/625000000) hp18 hc18 (by norm_num)
  have hi18 : (946749001/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (992188393/10000000000) := imul_nn (946749001/10000000000) (992188393/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (283863771/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1276754151/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3552609087/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (861424313/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp118 rp119 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1916367047/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1884681107/10000000000) := imul_px (-1916367047/10000000000) (-1884681107/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-129448853/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-474784457/10000000000) := imul_px (-129448853/2500000000) (-474784457/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-269727901/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-151981739/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (121392547/400000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (958084277/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp120 rp121 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-137430197/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-527802337/5000000000) := imul_px (-137430197/1250000000) (-527802337/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-159622311/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-311277883/2000000000) := imul_px (-159622311/1000000000) (-311277883/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2448081081/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-166353163/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (287718113/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2275947693/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp122 rp123 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (131662241/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (171370517/10000000000) := imul_nn (131662241/10000000000) (171370517/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1864935309/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1839709037/10000000000) := imul_px (-1864935309/10000000000) (-1839709037/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-57910471/250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1492161113/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-53293093/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (6816229/156250000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (35333706284328130763/819200000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2848197/524288) (2859067/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11147/2048) (5435/524288) (by norm_num) hx22
  have hc22r : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42184393/62500000) := cos_encl2 _ (11147/2048) (isub (412169683/625000000) (42184393/62500000) (imul_nn (6671929647/10000000000) (6672288161/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-77214719/10000000000) (77214719/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3689479997/5000000000) := sin_encl2 _ (11147/2048) (iadd (-1879423991/2500000000) (-3689479997/5000000000) (imul_py (-744852809/1000000000) (-1862031967/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-34583937/5000000000) (34583937/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (42184393/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3689479997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1187327817/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (122995987/1000000000) := imul_nn (1187327817/10000000000) (122995987/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1369947463/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-332131281/2500000000) := imul_px (-1369947463/10000000000) (-332131281/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-1129091023/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-262201243/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1796292207/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-223071617/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2983363/16777216) := rpow_mid 23 (by norm_num) rp126 rp127 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (17920917191137661393/409600000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6347159/1048576) (6368873/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6209/1024) (10857/1048576) (by norm_num) hx23
  have hc23r : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4891087921/5000000000) := cos_encl2 _ (6209/1024) (isub (9736520381/10000000000) (4891087921/5000000000) (imul_nn (4879543269/5000000000) (1951921937/2000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-22566157/10000000000) (22566157/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2078285549/10000000000) := sin_encl2 _ (6209/1024) (iadd (-570126299/2500000000) (-2078285549/10000000000) (imul_py (-1089726893/5000000000) (-2179336959/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-10105141/1000000000) (10105141/1000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4891087921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2078285549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (213786399/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (54359029/312500000) := imul_nn (213786399/1250000000) (54359029/312500000) hp23 hc23 (by norm_num)
  have hi23 : (-405524661/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-182533047/5000000000) := imul_px (-405524661/10000000000) (-182533047/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (581200169/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (295457537/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-550454217/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-628676281/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2914243/16777216) := rpow_mid 24 (by norm_num) rp128 rp129 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (36328333334696568431/819200000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (50491/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (767/2048) (1403/131072) (by norm_num) hx24
  have hc24r : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168252609/1250000000) := cos_encl2 _ (767/2048) (isub (9267173053/10000000000) (1168252609/1250000000) (imul_nn (74450643/80000000) (186137271/200000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-19578661/5000000000) (19578661/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878901203/5000000000) := sin_encl2 _ (767/2048) (iadd (444793843/1250000000) (1878901203/5000000000) (imul_nn (3657971789/10000000000) (3658181361/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-19924209/2000000000) (19924209/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1168252609/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1878901203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (63594713/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (12683019/78125000) := imul_nn (63594713/400000000) (12683019/78125000) hp24 hc24 (by norm_num)
  have hi24 : (305233717/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (81592421/1250000000) := imul_nn (305233717/5000000000) (81592421/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (1085533997/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3100714117/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-795674717/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-302306597/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2849451/16777216) := rpow_mid 25 (by norm_num) rp130 rp131 h1 h2
  have hx25r : (4599371194257200417/102400000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (4599371194257200417/102400000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (978353/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1933/2048) (11343/1048576) (by norm_num) hx25
  have hc25r : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5954367267/10000000000) := cos_encl2 _ (1933/2048) (isub (577881869/1000000000) (5954367267/10000000000) (imul_nn (5866421347/10000000000) (586676461/1000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-87602657/10000000000) (87602657/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8161678077/10000000000) := sin_encl2 _ (1933/2048) (iadd (8034276473/10000000000) (8161678077/10000000000) (imul_nn (8097740363/10000000000) (8098214187/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6346389/1000000000) (6346389/1000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5954367267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8161678077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (484606109/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (505646401/5000000000) := imul_nn (484606109/5000000000) (505646401/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (673746603/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (693091803/5000000000) := imul_nn (673746603/5000000000) (693091803/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (785070053/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4112006919/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-60964057/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (195392603/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2788557/16777216) := rpow_mid 26 (by norm_num) rp132 rp133 h1 h2
  have hx26r : (37243301526112758447/819200000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (93152238118597895171/2048000000000000000) := imul_nn (37243301526112758447/819200000000000000) (93152238118597895171/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1552639/1048576) (1575681/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3055/2048) (11521/1048576) (by norm_num) hx26
  have hc26r : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (899675869/10000000000) := cos_encl2 _ (3055/2048) (isub (340284791/5000000000) (899675869/10000000000) (imul_nn (395049439/5000000000) (790146573/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-6845581/625000000) (6845581/625000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2494354027/2500000000) := sin_encl2 _ (3055/2048) (iadd (77808213/78125000) (2494354027/2500000000) (imul_nn (2492033207/2500000000) (623045909/625000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-2170391/2500000000) (2170391/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (899675869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2494354027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (22337477/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (149535981/10000000000) := imul_nn (22337477/2000000000) (149535981/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (326886507/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (331671161/2000000000) := imul_nn (326886507/2000000000) (331671161/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (3251967597/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (42615429/100000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1390576307/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2439926217/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (337031/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1365595/8388608) := rpow_mid 27 (by norm_num) rp134 rp135 h1 h2
  have hx27r : (4709338901910585313/102400000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (94231271835955502339/2048000000000000000) := imul_nn (4709338901910585313/102400000000000000) (94231271835955502339/2048000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (263069/131072) (265955/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4133/2048) (1443/131072) (by norm_num) hx27
  have hc27r : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2112766521/5000000000) := cos_encl2 _ (4133/2048) (isub (-22121601/50000000) (-2112766521/5000000000) (imul_py (-2162528837/5000000000) (-270299723/625000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-49631263/5000000000) (49631263/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4531963583/5000000000) := sin_encl2 _ (4133/2048) (iadd (8968149771/10000000000) (4531963583/5000000000) (imul_nn (9015765267/10000000000) (901631167/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5951937/1250000000) (5951937/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2112766521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4531963583/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-22507569/312500000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-135816157/2000000000) := imul_px (-22507569/312500000) (-135816157/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (720630761/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (295106259/2000000000) := imul_nn (720630761/5000000000) (295106259/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (2531725389/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (716492423/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2831837829/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (489432189/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2642403/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2677027/16777216) := rpow_mid 28 (by norm_num) rp136 rp137 h1 h2
  have hx28r : (19045214877900971599/409600000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (11908882393805623683/256000000000000000) := imul_nn (19045214877900971599/409600000000000000) (11908882393805623683/256000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2636963/1048576) (2660189/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5173/2048) (11613/1048576) (by norm_num) hx28
  have hc28r : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2024787721/2500000000) := cos_encl2 _ (5173/2048) (isub (-4113788591/5000000000) (-2024787721/2500000000) (imul_py (-8163614363/10000000000) (-8163113703/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-63962819/10000000000) (63962819/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1466456411/2500000000) := sin_encl2 _ (5173/2048) (iadd (710580883/1250000000) (1466456411/2500000000) (imul_nn (721882407/1250000000) (1443853363/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2825381/312500000) (2825381/312500000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2024787721/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1466456411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1312818901/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1275612151/10000000000) := imul_px (-1312818901/10000000000) (-1275612151/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (35813161/400000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (187194033/2000000000) := imul_nn (35813161/400000000) (187194033/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (152363311/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (576712491/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1863583427/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4851427677/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1295733/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2625783/16777216) := rpow_mid 29 (by norm_num) rp138 rp139 h1 h2
  have hx29r : (4811444829070571321/102400000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (770194840601352309/16384000000000000) := imul_nn (4811444829070571321/102400000000000000) (770194840601352309/16384000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (393801/131072) (396727/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (193/64) (1463/131072) (by norm_num) hx29
  have hc29r : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1981224901/2000000000) := cos_encl2 _ (193/64) (isub (-2483697179/2500000000) (-1981224901/2000000000) (imul_py (-1240095701/1250000000) (-9920147613/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-3505777/2500000000) (3505777/2500000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (136708143/1000000000) := sin_encl2 _ (193/64) (iadd (1145535879/10000000000) (136708143/1000000000) (imul_nn (1256269523/10000000000) (628173893/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-27683411/2500000000) (27683411/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2483697179/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-1981224901/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (1145535879/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (136708143/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-777441243/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-765066887/5000000000) := imul_px (-777441243/5000000000) (-765066887/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (88471689/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (213960361/10000000000) := imul_nn (88471689/5000000000) (213960361/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-167987999/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (77671619/1000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (488013779/1250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2532694019/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-87228869/2500000000) (75463359/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (1702418673/312500000) (35357546239/5000000000) hT hI29 (by norm_num)
  have e3 := icmul (-22545796047/5000000000) (-22186939723/5000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (4518444983/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (105968559/40000000) := iadd (4518444983/5000000000) (105968559/40000000) (iadd (2706424103/500000000) (17716504799/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4690375859/10000000000) (677706683/625000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2275467283/10000000000) (-1738549087/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (2565678981/5000000000) (6204850469/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-9156677241/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (7987416249/10000000000) := isub (-9156677241/10000000000) (7987416249/10000000000) (isub (-737956693/2500000000) (13118774211/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (42586731/625000000) (698482367/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (617260667/2500000000) (597396551/2000000000) hT hi29 (by norm_num)
  have hY := iadd (787607591/2500000000) (1842732561/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21706857987/10000000000) (-10675634259/5000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-48057503/5000000000) (-39397549/5000000000) hM hi29 (by norm_num)
  have hYI := isub (-21628062889/10000000000) (-2656894189/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1951433184147/10000000000) (-1949554067253/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3542971611/2500000000) (7634620667/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (149153926127/5000000000) (303424928063/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (125381073/5000000000) (326701239/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (93299567/3125000) (151875814651/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2374187593/10000000000) (-135530513/625000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-8350586971/2000000000) (-1379842729/400000000) hw hi29 (by norm_num)
  have hZI := isub (4015235079/1250000000) (39584446647/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8052084457/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (12894887039/5000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1563203769/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (2364399513/1250000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8052084457/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1563203769/10000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (141/256) (71/128) (28591/2048) (2625783/16777216) (8052084457/10000000000) (1563203769/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6608493067/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-822837637/1250000000) := imul_px (-6608493067/10000000000) (-822837637/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1668002219/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1631902913/10000000000) := imul_px (-1668002219/10000000000) (-1631902913/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3391506933/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (427162363/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1668002219/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1631902913/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt143.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5052901573/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2508056341/5000000000) := imul_px (-5052901573/10000000000) (-2508056341/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (999174397/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2044758249/10000000000) := imul_nn (999174397/5000000000) (2044758249/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-20767433/125000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-799406889/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (13213863/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (51606917/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (101413903/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4099481619/10000000000) := imul_nn (101413903/250000000) (4099481619/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (268880763/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2201818929/10000000000) := imul_nn (268880763/1250000000) (2201818929/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (59879037/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2500667841/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2481392679/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (522934853/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1838372599/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-72686781/200000000) := imul_px (-1838372599/5000000000) (-72686781/200000000) hp5 hc5 (by norm_num)
  have hi5 : (-92146059/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-358502381/2000000000) := imul_px (-92146059/500000000) (-358502381/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-640791859/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1133671209/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (638471499/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (20554059/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3638290623/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (229367773/625000000) := imul_nn (3638290623/10000000000) (229367773/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-263061931/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-239664471/5000000000) := imul_px (-263061931/5000000000) (-239664471/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (471341381/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2536213159/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (112347637/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (171416709/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1476310319/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-142521311/1000000000) := imul_px (-1476310319/10000000000) (-142521311/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1518738339/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3079783893/10000000000) := imul_nn (1518738339/5000000000) (3079783893/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (440198293/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1111000049/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (629964863/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3422617311/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-117799413/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2307360453/10000000000) := imul_px (-117799413/500000000) (-2307360453/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1066097169/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-83289573/400000000) := imul_px (-1066097169/5000000000) (-83289573/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-737795837/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-299090101/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1017629977/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (670188993/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (525654389/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1075703593/5000000000) := imul_nn (525654389/2500000000) (1075703593/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-82366899/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-125612107/625000000) := imul_px (-82366899/400000000) (-125612107/625000000) hp9 hs9 (by norm_num)
  have hS9 : (313512941/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (477523391/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-520771249/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-334707863/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp165 rp166 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1043900139/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2134631657/10000000000) := imul_nn (1043900139/5000000000) (2134631657/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (55550431/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (456605269/2500000000) := imul_nn (55550431/312500000) (456605269/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (33935327/125000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3089678439/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (368035647/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (23140107/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1205537021/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-578442749/5000000000) := imul_px (-1205537021/10000000000) (-578442749/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2331868173/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2372832839/10000000000) := imul_nn (2331868173/10000000000) (2372832839/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1509289139/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1932792941/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3067939467/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3529838189/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt170.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt170.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt170.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt170.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2507413431/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2478634887/10000000000) := imul_px (-2507413431/10000000000) (-2478634887/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-11735253/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-24946833/1000000000) := imul_px (-11735253/400000000) (-24946833/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-249531073/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-272920973/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1387279071/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3280369859/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-52268443/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-789310839/10000000000) := imul_px (-52268443/625000000) (-789310839/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1137468713/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1119132113/5000000000) := imul_px (-1137468713/5000000000) (-1119132113/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-91720969/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-267030557/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (124905179/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1042105633/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1438472907/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1484602471/10000000000) := imul_nn (1438472907/10000000000) (1484602471/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1799976267/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-87804557/500000000) := imul_px (-1799976267/10000000000) (-87804557/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-395946473/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (74724843/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1300355551/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-713985507/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt179.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2194491991/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (277641079/1250000000) := imul_nn (2194491991/10000000000) (277641079/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (77636537/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (49279889/2500000000) := imul_nn (77636537/5000000000) (49279889/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (899272759/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1185289159/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1145082477/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-516865951/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp183 rp184 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1167451001/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (606564611/5000000000) := imul_nn (1167451001/10000000000) (606564611/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1753898793/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1795151713/10000000000) := imul_nn (1753898793/10000000000) (1795151713/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2965996519/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (179185377/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (152204079/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (639142881/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt185.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt185.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt185.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt185.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-135694597/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-124783857/2500000000) := imul_px (-135694597/2500000000) (-124783857/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (79320117/400000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2015081979/10000000000) := imul_nn (79320117/400000000) (2015081979/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2423218131/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (192785757/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2591819241/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3293367741/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp189 rp190 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-439379783/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1718602401/10000000000) := imul_px (-439379783/2500000000) (-1718602401/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (969403147/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1014312883/10000000000) := imul_nn (969403147/10000000000) (1014312883/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (665698999/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1365969711/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (890305597/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (269230039/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1903331333/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1872687849/10000000000) := imul_px (-1903331333/10000000000) (-1872687849/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-237416349/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-432824373/10000000000) := imul_px (-237416349/5000000000) (-432824373/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-618816167/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-253359069/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (308638969/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3874856251/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp195 rp196 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-558587347/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-42929797/400000000) := imul_px (-558587347/5000000000) (-42929797/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-778486259/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1516776971/10000000000) := imul_px (-778486259/5000000000) (-1516776971/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-588701757/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1579963063/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (382354293/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (29475991/125000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp198 rp199 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt197.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt197.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt197.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt197.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (93537757/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (132570661/10000000000) := imul_nn (93537757/10000000000) (132570661/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1845159803/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-72837541/400000000) := imul_px (-1845159803/10000000000) (-72837541/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-2261269271/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-723696201/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-315742631/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (107428151/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt200.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (71628683/625000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (594187083/5000000000) := imul_nn (71628683/625000000) (594187083/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1377017419/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-66816833/500000000) := imul_px (-1377017419/10000000000) (-66816833/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-1115210343/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-64754559/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-33855201/200000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-159839181/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp204 rp205 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt203.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt203.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt203.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt203.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1680932451/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (855266421/5000000000) := imul_nn (1680932451/10000000000) (855266421/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-435851073/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-395080907/10000000000) := imul_px (-435851073/10000000000) (-395080907/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (141430527/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (725757303/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2128611123/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-298569203/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp207 rp208 h1 h2
  have hx24r : (22694482402507934141/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (36328333334717624333/819200000000000000) := imul_nn (22694482402507934141/512000000000000000) (36328333334717624333/819200000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (359513/1048576) (381863/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (181/512) (11175/1048576) (by norm_num) hx24
  have hc24r : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883701903/2000000000) := cos_encl2 _ (181/512) (isub (1168023239/1250000000) (1883701903/2000000000) (imul_nn (4690540663/5000000000) (9381614101/10000000000) pt206.1 hd24.1 (by norm_num)) (imul_px (-18447707/5000000000) (18447707/5000000000) pt206.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780982207/5000000000) := sin_encl2 _ (181/512) (iadd (168090113/500000000) (1780982207/5000000000) (imul_nn (692357007/2000000000) (3461981639/10000000000) pt206.2 hd24.1 (by norm_num)) (imul_px (-3999311/400000000) (3999311/400000000) pt206.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1168023239/1250000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1883701903/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (168090113/500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1780982207/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (791650993/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (80791689/500000000) := imul_nn (791650993/5000000000) (80791689/500000000) hp24 hc24 (by norm_num)
  have hi24 : (284816047/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (122217691/2000000000) := imul_nn (284816047/5000000000) (122217691/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (1074512047/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1533674193/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1558979029/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-583188357/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1365928579/10000000000) (-474296333/5000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-4350754219/2000000000) (-2033470731/2500000000) hT hI24 (by norm_num)
  have e3 := icmul (2374952979/625000000) (242375067/62500000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (1487954799/1000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (2969753513/1000000000) := iadd (1487954799/1000000000) (2969753513/1000000000) (iadd (-11559849837/5000000000) (-908247559/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29973009873/10000000000) (21400671021/5000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (51484597/2000000000) (694232849/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (854448141/625000000) (366653073/250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (1826581763/1250000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (28872748801/10000000000) := isub (1826581763/1250000000) (28872748801/10000000000) (isub (457480891/156250000) (42543919057/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-719550981/10000000000) (-21839981/312500000) hM hr24 (by norm_num)
  have u2 := imul_nn (7944810123/10000000000) (4263520587/5000000000) hT hi24 (by norm_num)
  have hY := iadd (3612629571/5000000000) (3914080891/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22082733363/10000000000) (2818389273/1250000000) hT hr24 (by norm_num)
  have v2 := imul_py (-17007833/625000000) (-125719583/5000000000) hM hi24 (by norm_num)
  have hYI := isub (22334172529/10000000000) (2852404939/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-974794428647/5000000000) (-389542121887/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15254821777/10000000000) (16352176667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-315021153273/10000000000) (-308381407607/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (868963607/10000000000) (499631319/5000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-157076094833/5000000000) (-307382144969/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2415298961/10000000000) (330279993/1250000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-119137124269/10000000000) (-22189569459/2000000000) hw hi24 (by norm_num)
  have hZI := isub (7085196641/625000000) (121779364213/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2468665221/2500000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (5003521289/2000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3596656383/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (566515861/312500000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2468665221/2500000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3596656383/10000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (71/128) (143/256) (57155/4096) (2878289/16777216) (2468665221/2500000000) (3596656383/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7141/512) ≤ t) (h4 : t ≤ (57155/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7141/512) ≤ t ∧ t ≤ (57155/4096) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp209 rp210 h1 h2
  have hx2r : (2474882008185959487/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3961682710495446727/409600000000000000) := imul_nn (2474882008185959487/256000000000000000) (3961682710495446727/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1774359/524288) (1776873/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (867/256) (1257/524288) (by norm_num) hx2
  have hc2r : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9695221123/10000000000) := cos_encl2 _ (867/256) (isub (-970688563/1000000000) (-9695221123/10000000000) (imul_py (-4850533659/5000000000) (-1940207887/2000000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-727289/1250000000) (727289/1250000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240352089/1000000000) := sin_encl2 _ (867/256) (iadd (-306255651/1250000000) (-240352089/1000000000) (imul_py (-2426786537/10000000000) (-2426779561/10000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-23258671/10000000000) (23258671/10000000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-970688563/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9695221123/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-306255651/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-240352089/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1647655941/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6564901807/10000000000) := imul_px (-1647655941/2500000000) (-6564901807/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1663491957/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1627490331/10000000000) := imul_px (-1663491957/10000000000) (-1627490331/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (852344059/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3435098193/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1663491957/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1627490331/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp211 rp212 h1 h2
  have hx3r : (3922595176686159049/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12558237071775327569/819200000000000000) := imul_nn (3922595176686159049/256000000000000000) (12558237071775327569/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (361237/131072) (362219/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (1413/512) (491/131072) (by norm_num) hx3
  have hc3r : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9265830587/10000000000) := cos_encl2 _ (1413/512) (isub (-74350499/80000000) (-9265830587/10000000000) (imul_py (-9279854037/10000000000) (-371191557/400000000) pt143.1 hd3.1 (by norm_num)) (imul_px (-6979169/5000000000) (6979169/5000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (37609281/100000000) := sin_encl2 _ (1413/512) (iadd (92284417/250000000) (37609281/100000000) (imul_nn (3726139317/10000000000) (3726165463/10000000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-34762637/10000000000) (34762637/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74350499/80000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9265830587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92284417/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (37609281/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5031263561/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4994632601/10000000000) := imul_px (-5031263561/10000000000) (-4994632601/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1989791431/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (254500249/1250000000) := imul_nn (1989791431/10000000000) (254500249/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-64875493/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-194941801/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (163149737/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (408511661/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp213 rp214 h1 h2
  have hx4r : (4949764016375239539/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (792336542098581809/40960000000000000) := imul_nn (4949764016375239539/256000000000000000) (792336542098581809/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (509039/1048576) (519057/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (251/512) (5009/1048576) (by norm_num) hx4
  have hc4r : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8844716779/10000000000) := cos_encl2 _ (251/512) (isub (8799633191/10000000000) (8844716779/10000000000) (imul_nn (1764424931/2000000000) (1764445063/2000000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-2811433/1250000000) (2811433/1250000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1187617523/2500000000) := sin_encl2 _ (251/512) (iadd (1166532407/2500000000) (1187617523/2500000000) (imul_nn (4708272999/10000000000) (4708326721/10000000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-42143371/10000000000) (42143371/10000000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8799633191/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8844716779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1166532407/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1187617523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3152069/7812500) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4077341907/10000000000) := imul_nn (3152069/7812500) (4077341907/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (427885837/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1094963879/5000000000) := imul_nn (427885837/2000000000) (1094963879/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (482552199/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2517807499/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2465728659/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2598439419/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp215 rp216 h1 h2
  have hx5r : (11492996132685245547/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1839748477704437069/81920000000000000) := imul_nn (11492996132685245547/512000000000000000) (1839748477704437069/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3772461/1048576) (3783635/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7379/2048) (5587/1048576) (by norm_num) hx5
  have hc5r : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8930296553/10000000000) := cos_encl2 _ (7379/2048) (isub (-561116831/625000000) (-8930296553/10000000000) (imul_py (-2238536619/2500000000) (-8954019373/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-1186141/500000000) (1186141/500000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4404559583/10000000000) := sin_encl2 _ (7379/2048) (iadd (-1125010341/2500000000) (-4404559583/10000000000) (imul_py (-2226166037/5000000000) (-4452268873/10000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-4770929/1000000000) (4770929/1000000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-561116831/625000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8930296553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1125010341/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4404559583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3653702279/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-72231239/200000000) := imul_px (-3653702279/10000000000) (-72231239/200000000) hp5 hc5 (by norm_num)
  have hi5 : (-915685607/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1781277889/10000000000) := imul_px (-915685607/5000000000) (-1781277889/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-310235321/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1093754451/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (126871489/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (81716153/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp217 rp218 h1 h2
  have hx6r : (12794954369750871061/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4096320498551214059/163840000000000000) := imul_nn (12794954369750871061/512000000000000000) (4096320498551214059/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (100607/16384) (100801/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (3147/512) (97/16384) (by norm_num) hx6
  have hc6r : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9914777763/10000000000) := cos_encl2 _ (3147/512) (isub (4949233997/5000000000) (9914777763/10000000000) (imul_nn (9906536067/10000000000) (990670969/1000000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-8068073/10000000000) (8068073/10000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816009/2000000000) := sin_encl2 _ (3147/512) (iadd (-568563/4000000) (-260816009/2000000000) (imul_py (-272551143/2000000000) (-136273183/1000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-11730357/2000000000) (11730357/2000000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4949233997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9914777763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-568563/4000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-260816009/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (451614369/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3644288413/10000000000) := imul_nn (451614369/1250000000) (3644288413/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-261227181/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-29749113/625000000) := imul_px (-261227181/5000000000) (-29749113/625000000) hp6 hs6 (by norm_num)
  have hS6 : (592993417/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1275266981/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (111903083/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (170587861/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp219 rp220 h1 h2
  have hx7r : (13895744374397320439/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5560924728465366981/204800000000000000) := imul_nn (13895744374397320439/512000000000000000) (5560924728465366981/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2104625/1048576) (2118351/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/512) (6863/1048576) (by norm_num) hx7
  have hc7r : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2113082797/5000000000) := cos_encl2 _ (1031/512) (isub (-543066221/1250000000) (-2113082797/5000000000) (imul_py (-535674197/1250000000) (-2142650893/5000000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-924003/156250000) (924003/156250000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9063279337/10000000000) := sin_encl2 _ (1031/512) (iadd (4503494717/5000000000) (9063279337/10000000000) (imul_nn (4517518811/5000000000) (9035231149/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-7012047/2500000000) (7012047/2500000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-543066221/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2113082797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4503494717/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9063279337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1465131009/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1414420997/10000000000) := imul_px (-1465131009/10000000000) (-1414420997/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3014476053/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1528231167/5000000000) := imul_nn (3014476053/10000000000) (1528231167/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (906842659/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (227222593/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24424837/78125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (424704757/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp221 rp222 h1 h2
  have hx8r : (14849292049129032041/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23770096262952390337/819200000000000000) := imul_nn (14849292049129032041/512000000000000000) (23770096262952390337/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1014349/262144) (1018035/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7939/2048) (1843/262144) (by norm_num) hx8
  have hc8r : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1474368463/2000000000) := cos_encl2 _ (7939/2048) (isub (-7466303427/10000000000) (-1474368463/2000000000) (imul_py (-148383291/200000000) (-927372649/1250000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-47138877/10000000000) (47138877/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3326298661/5000000000) := sin_encl2 _ (7939/2048) (iadd (-675708371/1000000000) (-3326298661/5000000000) (imul_py (-6704923369/10000000000) (-6704757663/10000000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-52160341/10000000000) (52160341/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7466303427/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1474368463/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-675708371/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3326298661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2336928671/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-228869403/1000000000) := imul_px (-2336928671/10000000000) (-228869403/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-264368151/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-51634853/250000000) := imul_px (-264368151/1250000000) (-51634853/250000000) hp8 hs8 (by norm_num)
  have hS8 : (-357521503/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-230516213/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (126429241/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (41632623/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp223 rp224 h1 h2
  have hx9r : (3922595176687815761/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (25116474143540515841/819200000000000000) := imul_nn (3922595176687815761/128000000000000000) (25116474143540515841/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5780307/1048576) (5796013/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11305/2048) (7853/1048576) (by norm_num) hx9
  have hc9r : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3639140221/5000000000) := cos_encl2 _ (11305/2048) (isub (7174545121/10000000000) (3639140221/5000000000) (imul_nn (144526229/200000000) (7226514113/10000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-51766329/10000000000) (51766329/10000000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857811887/10000000000) := sin_encl2 _ (11305/2048) (iadd (-6966247417/10000000000) (-6857811887/10000000000) (imul_py (-276485063/400000000) (-6911932729/10000000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-27060421/5000000000) (27060421/5000000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7174545121/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3639140221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6966247417/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6857811887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (416929571/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (426604211/2000000000) := imul_nn (416929571/2000000000) (426604211/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2041574591/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-398523463/2000000000) := imul_px (-2041574591/10000000000) (-398523463/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (654561843/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (98043999/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1030140663/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-660373379/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp225 rp226 h1 h2
  have hx10r : (1644276014906379851/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13160425099012568139/409600000000000000) := imul_nn (1644276014906379851/51200000000000000) (13160425099012568139/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (366391/524288) (374473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1447/2048) (4041/524288) (by norm_num) hx10
  have hc10r : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3828072921/5000000000) := cos_encl2 _ (1447/2048) (isub (3777921611/5000000000) (3828072921/5000000000) (imul_nn (7605881567/10000000000) (7606107497/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-10007669/2000000000) (10007669/2000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (818838351/1250000000) := sin_encl2 _ (1447/2048) (iadd (6433264363/10000000000) (818838351/1250000000) (imul_nn (3245944583/5000000000) (1298416401/2000000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-58624803/10000000000) (58624803/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3777921611/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3828072921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6433264363/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (818838351/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (413821139/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1057758889/5000000000) := imul_nn (413821139/2000000000) (1057758889/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (880848341/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1810066971/10000000000) := imul_nn (880848341/5000000000) (1810066971/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1361833769/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (386994721/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (731556019/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (143711699/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp227 rp228 h1 h2
  have hx11r : (8561685071523238097/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27410340863368375353/819200000000000000) := imul_nn (8561685071523238097/256000000000000000) (27410340863368375353/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2126671/1048576) (2143409/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2085/1024) (8369/1048576) (by norm_num) hx11
  have hc11r : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4415765883/10000000000) := cos_encl2 _ (2085/1024) (isub (-113964047/250000000) (-4415765883/10000000000) (imul_py (-4487235343/10000000000) (-224354621/500000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-71326537/10000000000) (71326537/10000000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4486260123/5000000000) := sin_encl2 _ (2085/1024) (iadd (8900607657/10000000000) (4486260123/5000000000) (imul_nn (8936421631/10000000000) (279272071/312500000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-17906987/5000000000) (17906987/5000000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-113964047/250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4415765883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8900607657/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4486260123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-298574487/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1146099819/10000000000) := imul_px (-298574487/2500000000) (-1146099819/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1155064047/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2350711211/10000000000) := imul_nn (1155064047/5000000000) (2350711211/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (152936959/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1949857949/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3041684113/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3500404803/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp229 rp230 h1 h2
  have hx12r : (17744718386129416883/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28404967913736835883/819200000000000000) := imul_nn (17744718386129416883/512000000000000000) (28404967913736835883/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3399193/1048576) (3416551/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (13/4) (8679/1048576) (by norm_num) hx12
  have hc12r : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966000493/5000000000) := cos_encl2 _ (13/4) (isub (-9950252007/10000000000) (-4966000493/5000000000) (imul_py (-9941296761/10000000000) (-1242619529/1250000000) pt170.1 hd12.1 (by norm_num)) (imul_nx (-4477623/5000000000) (4477623/5000000000) pt170.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249907693/2500000000) := sin_encl2 _ (13/4) (iadd (-1164234857/10000000000) (-249907693/2500000000) (imul_py (-540975673/5000000000) (-1081914283/10000000000) pt170.2 hd12.1 (by norm_num)) (imul_nx (-82283511/10000000000) (82283511/10000000000) pt170.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9950252007/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4966000493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1164234857/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-249907693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2483192587/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1227346153/5000000000) := imul_px (-2483192587/10000000000) (-1227346153/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-36318419/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-24705857/1000000000) := imul_px (-36318419/1250000000) (-24705857/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-953822997/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-504834357/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2751136761/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3253346233/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp231 rp232 h1 h2
  have hx13r : (18316303361626137459/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2931993610515303733/81920000000000000) := imul_nn (18316303361626137459/512000000000000000) (2931993610515303733/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4569799/1048576) (4587833/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8943/2048) (9017/1048576) (by norm_num) hx13
  have hc13r : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-826856553/2500000000) := cos_encl2 _ (8943/2048) (isub (-433670349/1250000000) (-826856553/2500000000) (imul_py (-677691429/2000000000) (-3388331859/10000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-80905647/10000000000) (80905647/10000000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9378933373/10000000000) := sin_encl2 _ (8943/2048) (iadd (-4718778917/5000000000) (-9378933373/10000000000) (imul_py (-9408419537/10000000000) (-940807167/1000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-29138297/10000000000) (29138297/10000000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-433670349/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-826856553/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4718778917/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9378933373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-206989431/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-781442077/10000000000) := imul_px (-206989431/2500000000) (-781442077/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2252257653/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2215950623/10000000000) := imul_px (-2252257653/10000000000) (-2215950623/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1781780721/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-643138217/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (124719777/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (103739561/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp233 rp234 h1 h2
  have hx14r : (235568854884698239/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3770883041855279189/102400000000000000) := imul_nn (235568854884698239/6400000000000000) (3770883041855279189/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5653577/1048576) (5671863/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2765/512) (9143/1048576) (by norm_num) hx14
  have hc14r : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6417306033/10000000000) := cos_encl2 _ (2765/512) (isub (125646927/200000000) (6417306033/10000000000) (imul_nn (793713187/1250000000) (6349946887/10000000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-33679573/5000000000) (33679573/5000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383475167/500000000) := sin_encl2 _ (2765/512) (iadd (-7780533027/10000000000) (-383475167/500000000) (imul_py (-3862582509/5000000000) (-7724871349/10000000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-55368009/10000000000) (55368009/10000000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (125646927/200000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6417306033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7780533027/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-383475167/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1423720049/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (734688313/5000000000) := imul_nn (1423720049/10000000000) (734688313/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1781515999/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1738080817/10000000000) := imul_px (-1781515999/10000000000) (-1738080817/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2797349/78125000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5721881/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1282636891/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-700685207/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp235 rp236 h1 h2
  have hx15r : (19338186486064176211/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120920788471912429/3200000000000000) := imul_nn (19338186486064176211/512000000000000000) (120920788471912429/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (73963/1048576) (92949/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (163/2048) (9493/1048576) (by norm_num) hx15
  have hc15r : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246942731/1250000000) := cos_encl2 _ (163/2048) (isub (9960737643/10000000000) (1246942731/1250000000) (imul_nn (9967935491/10000000000) (1246043/1250000) pt179.1 hd15.1 (by norm_num)) (imul_px (-899731/1250000000) (899731/1250000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (885304143/10000000000) := sin_encl2 _ (163/2048) (iadd (176195033/2500000000) (885304143/10000000000) (imul_nn (397512923/5000000000) (795058429/10000000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-45122857/5000000000) (45122857/5000000000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9960737643/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1246942731/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (176195033/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (885304143/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2171400381/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1098878271/5000000000) := imul_nn (2171400381/10000000000) (1098878271/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (19204901/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (195045343/10000000000) := imul_nn (19204901/1250000000) (195045343/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1813339709/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1190428367/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1128997683/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-63204983/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp237 rp238 h1 h2
  have hx16r : (9899528032753785361/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7923365420983291839/204800000000000000) := imul_nn (9899528032753785361/256000000000000000) (7923365420983291839/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (127239/131072) (129657/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (2007/2048) (1209/131072) (by norm_num) hx16
  have hc16r : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5646991233/10000000000) := cos_encl2 _ (2007/2048) (isub (2746773573/5000000000) (5646991233/10000000000) (imul_nn (1114030141/2000000000) (2785193837/5000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-76603559/10000000000) (76603559/10000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8356245821/10000000000) := sin_encl2 _ (2007/2048) (iadd (515820669/625000000) (8356245821/10000000000) (imul_nn (1660902323/2000000000) (830486491/1000000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-51380911/10000000000) (51380911/10000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2746773573/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5646991233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (515820669/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8356245821/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (230975061/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (300015393/2500000000) := imul_nn (230975061/2000000000) (300015393/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (433751481/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (887907301/5000000000) := imul_nn (433751481/2500000000) (887907301/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1484107507/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1790459153/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (606008241/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (635087369/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp239 rp240 h1 h2
  have hx17r : (5057994122474681479/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32386461735916835841/819200000000000000) := imul_nn (5057994122474681479/128000000000000000) (32386461735916835841/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (238055/131072) (240537/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3739/2048) (1241/131072) (by norm_num) hx17
  have hc17r : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1214814183/5000000000) := cos_encl2 _ (3739/2048) (isub (-2612985009/10000000000) (-1214814183/5000000000) (imul_py (-504272639/2000000000) (-126062509/500000000) pt185.1 hd17.1 (by norm_num)) (imul_px (-45810907/5000000000) (45810907/5000000000) pt185.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (388031589/400000000) := sin_encl2 _ (3739/2048) (iadd (2413152763/2500000000) (388031589/400000000) (imul_nn (9676483517/10000000000) (483845863/500000000) pt185.2 hd17.1 (by norm_num)) (imul_nx (-4774493/2000000000) (4774493/2000000000) pt185.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2612985009/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1214814183/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2413152763/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (388031589/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-536804437/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-98728387/2000000000) := imul_px (-536804437/10000000000) (-98728387/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (49029449/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (249112937/1250000000) := imul_nn (49029449/250000000) (249112937/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2431410577/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3087276371/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2567186201/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1631539117/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp241 rp242 h1 h2
  have hx18r : (2580018090391224323/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1651991978226064643/40960000000000000) := imul_nn (2580018090391224323/64000000000000000) (1651991978226064643/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2740309/1048576) (2760619/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1343/512) (10155/1048576) (by norm_num) hx18
  have hc18r : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172740053/200000000) := cos_encl2 _ (1343/512) (isub (-1746681351/2000000000) (-172740053/200000000) (imul_py (-2171352089/2500000000) (-8685001049/10000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-47998399/10000000000) (47998399/10000000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5040290499/10000000000) := sin_encl2 _ (1343/512) (iadd (76122333/156250000) (5040290499/10000000000) (imul_nn (2477971847/5000000000) (4956176117/10000000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-42057191/5000000000) (42057191/5000000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1746681351/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-172740053/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (76122333/156250000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (5040290499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1737787623/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-424826873/2500000000) := imul_px (-1737787623/10000000000) (-424826873/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (59907473/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (250731321/2500000000) := imul_nn (59907473/625000000) (250731321/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (346811477/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1387968879/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3525705769/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2133001759/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp243 rp244 h1 h2
  have hx19r : (21026238750220828359/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4207235246357727227/102400000000000000) := imul_nn (21026238750220828359/512000000000000000) (4207235246357727227/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1765647/524288) (1775857/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6917/2048) (5105/524288) (by norm_num) hx19
  have hc19r : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1939990081/2000000000) := cos_encl2 _ (6917/2048) (isub (-974591597/1000000000) (-1939990081/2000000000) (imul_py (-194463273/200000000) (-388908109/400000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-71101/31250000) (71101/31250000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2241897897/10000000000) := sin_encl2 _ (6917/2048) (iadd (-1215678923/5000000000) (-2241897897/10000000000) (imul_py (-2336683257/10000000000) (-1168286243/5000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-94674589/10000000000) (94674589/10000000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-974591597/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1939990081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1215678923/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2241897897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-94078247/500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1851272147/10000000000) := imul_px (-94078247/500000000) (-1851272147/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-469402537/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-17114987/400000000) := imul_px (-469402537/10000000000) (-17114987/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-593970993/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-115825817/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (23877369/78125000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3838128843/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp245 rp246 h1 h2
  have hx20r : (21392524165442322909/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34244215619005913297/819200000000000000) := imul_nn (21392524165442322909/512000000000000000) (34244215619005913297/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4281501/1048576) (4302691/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8383/2048) (10595/1048576) (by norm_num) hx20
  have hc20r : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5720663177/10000000000) := cos_encl2 _ (8383/2048) (isub (-588553331/1000000000) (-5720663177/10000000000) (imul_py (-1450811591/2500000000) (-5802950123/10000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-41143473/5000000000) (41143473/5000000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042399809/5000000000) := sin_encl2 _ (8383/2048) (iadd (-8202489427/10000000000) (-4042399809/5000000000) (imul_py (-254495387/312500000) (-8143436661/10000000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-58637043/10000000000) (58637043/10000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-588553331/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5720663177/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8202489427/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4042399809/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-220835543/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1060758989/10000000000) := imul_px (-220835543/2000000000) (-1060758989/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-769429511/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-187391383/1250000000) := imul_px (-769429511/5000000000) (-187391383/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-2292119701/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1524062257/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (151744421/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2338997779/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp247 rp248 h1 h2
  have hx21r : (21740934727776236821/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (217512099910166887/5120000000000000) := imul_nn (21740934727776236821/512000000000000000) (217512099910166887/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2497523/524288) (2508301/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9777/2048) (5389/524288) (by norm_num) hx21
  have hc21r : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71757217/1000000000) := cos_encl2 _ (9777/2048) (isub (256177377/5000000000) (71757217/1000000000) (imul_nn (307473609/5000000000) (307489853/5000000000) pt197.1 hd21.1 (by norm_num)) (imul_nx (-6412029/625000000) (6412029/625000000) pt197.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9974223631/10000000000) := sin_encl2 _ (9777/2048) (iadd (-9987393279/10000000000) (-9974223631/10000000000) (imul_py (-1996214417/2000000000) (-399221793/400000000) pt197.2 hd21.1 (by norm_num)) (imul_px (-3160597/5000000000) (3160597/5000000000) pt197.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (256177377/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (71757217/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9987393279/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9974223631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (1848639/200000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (65501687/5000000000) := imul_nn (1848639/200000000) (65501687/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-455836453/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-449852829/2500000000) := imul_px (-455836453/2500000000) (-449852829/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2199687751/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1393058883/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-152950801/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (539586463/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp249 rp250 h1 h2
  have hx22r : (22073134159425000593/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (35333706284349163803/819200000000000000) := imul_nn (22073134159425000593/512000000000000000) (35333706284349163803/819200000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2837695/524288) (2848577/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5553/1024) (5441/524288) (by norm_num) hx22
  have hc22r : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264020627/400000000) := cos_encl2 _ (5553/1024) (isub (6442823241/10000000000) (264020627/400000000) (imul_nn (203796683/312500000) (326092253/500000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-15734123/2000000000) (15734123/2000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7512511513/10000000000) := sin_encl2 _ (5553/1024) (iadd (-3824142817/5000000000) (-7512511513/10000000000) (imul_py (-7580602683/10000000000) (-236881077/312500000) pt200.2 hd22.1 (by norm_num)) (imul_px (-67682951/10000000000) (67682951/10000000000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6442823241/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (264020627/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3824142817/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7512511513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1132304021/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (58705573/500000000) := imul_nn (1132304021/10000000000) (58705573/500000000) hp22 hc22 (by norm_num)
  have hi22 : (-680245321/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-165037257/1250000000) := imul_px (-680245321/5000000000) (-165037257/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-106738373/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-218947423/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-416598061/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-780711593/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1455585/8388608) := rpow_mid 23 (by norm_num) rp251 rp252 h1 h2
  have hx23r : (11195282097971659523/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (35841834382296367257/819200000000000000) := imul_nn (11195282097971659523/256000000000000000) (35841834382296367257/819200000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6325487/1048576) (6347537/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (1547/256) (11025/1048576) (by norm_num) hx23
  have hc23r : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868939773/5000000000) := cos_encl2 _ (1547/256) (isub (4843656547/5000000000) (4868939773/5000000000) (imul_nn (9712327881/10000000000) (9712864759/10000000000) pt203.1 hd23.1 (by norm_num)) (imul_nx (-25014787/10000000000) (25014787/10000000000) pt203.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18214997/80000000) := sin_encl2 _ (1547/256) (iadd (-248125329/1000000000) (-18214997/80000000) (imul_py (-2379129711/10000000000) (-594749551/2500000000) pt203.2 hd23.1 (by norm_num)) (imul_px (-102123579/10000000000) (102123579/10000000000) pt203.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4843656547/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4868939773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-248125329/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-18214997/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (415117559/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (211213699/1250000000) := imul_nn (415117559/2500000000) (211213699/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-21527261/500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-195135767/5000000000) := imul_px (-21527261/500000000) (-195135767/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (296543253/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1470762169/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-262117183/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1170983127/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-324601807/5000000000) (-129737673/5000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-7315091599/2500000000) (-8166006357/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (9547703857/2500000000) (4857915077/1250000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (4140622709/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (5567958139/2500000000) := iadd (4140622709/5000000000) (5567958139/2500000000) (iadd (-2990957001/1000000000) (-829574403/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8271935037/10000000000) (2565350701/1250000000) hT hS23 (by norm_num)
  have f2 := imul_nx (256152559/5000000000) (925601303/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-495127003/500000000) (-4488122641/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (2040322377/1250000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (598260811/200000000) := isub (2040322377/1250000000) (598260811/200000000) (isub (3673166867/5000000000) (2001050049/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-5966787/80000000) (-45403483/625000000) hM hr23 (by norm_num)
  have u2 := imul_px (-3003883307/5000000000) (-21772883/40000000) hT hi23 (by norm_num)
  have hY := iadd (-6753614989/10000000000) (-3084838239/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23159019443/10000000000) (5894491683/2500000000) hT hr23 (by norm_num)
  have v2 := imul_nx (42685949/2500000000) (23755669/1250000000) hM hi23 (by norm_num)
  have hYI := isub (22968974091/10000000000) (2925902867/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-974792139829/5000000000) (-1947706031799/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (255382061/156250000) (8721160889/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-20588945361/625000000) (-323410789427/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-750970827/10000000000) (-637877431/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-330174096603/10000000000) (-162024333429/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2713947591/10000000000) (1473622921/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (76013422081/10000000000) (4196920963/500000000) hw hi23 (by norm_num)
  have hZI := isub (-81224471669/10000000000) (-73066176239/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5084900349/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (24474550679/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4324675983/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (18163820983/10000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5084900349/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4324675983/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (143/256) (9/16) (57155/4096) (1455585/8388608) (5084900349/5000000000) (4324675983/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3300578297/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-328770481/500000000) := imul_px (-3300578297/5000000000) (-328770481/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-424167891/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-332233973/2000000000) := imul_px (-424167891/2500000000) (-332233973/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1699421703/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (171229519/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-424167891/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-332233973/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5067302197/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-314440873/625000000) := imul_px (-5067302197/10000000000) (-314440873/625000000) hp3 hc3 (by norm_num)
  have hi3 : (1961859553/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1003695671/5000000000) := imul_nn (1961859553/10000000000) (1003695671/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1668458791/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-401615897/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (265187989/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (346221477/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4037286211/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1020045423/2500000000) := imul_nn (4037286211/10000000000) (1020045423/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2187041967/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (279667033/1250000000) := imul_nn (2187041967/10000000000) (279667033/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (118441371/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (309214763/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (613057489/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2583557741/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3657403121/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-225888071/625000000) := imul_px (-3657403121/10000000000) (-225888071/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1882585133/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-915587063/5000000000) := imul_px (-1882585133/10000000000) (-915587063/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1288575701/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-142561379/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (569644823/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (150476723/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (455514891/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (367533119/1000000000) := imul_nn (455514891/1250000000) (367533119/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-483488487/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-436257147/10000000000) := imul_px (-483488487/10000000000) (-436257147/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2355543427/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1267420079/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5384771/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (79031617/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-37921087/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-366268099/2500000000) := imul_px (-37921087/250000000) (-366268099/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3017744411/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3060736289/10000000000) := imul_nn (3017744411/10000000000) (3060736289/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (838699947/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (534883881/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3103900747/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3376862757/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1163571853/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1139077723/5000000000) := imul_px (-1163571853/5000000000) (-1139077723/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-270484963/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2113911659/10000000000) := imul_px (-270484963/1250000000) (-2113911659/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1488443759/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-302096921/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (940021043/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (631475549/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1065820039/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (544892343/2500000000) := imul_nn (1065820039/5000000000) (544892343/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2028585157/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1979740561/10000000000) := imul_px (-2028585157/10000000000) (-1979740561/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (643196319/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (121397711/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-544282057/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-716789463/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp165 rp166 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (103012089/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (210715967/1000000000) := imul_nn (103012089/500000000) (210715967/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (904758789/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (464502941/2500000000) := imul_nn (904758789/5000000000) (464502941/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2703438099/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1539170679/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (90119183/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1141222301/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-124225287/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-298346729/2500000000) := imul_px (-124225287/1000000000) (-298346729/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (231287939/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (470868243/2000000000) := imul_nn (231287939/1000000000) (470868243/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1461185229/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (942477221/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1516916427/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (873890879/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2503061223/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1236798879/5000000000) := imul_px (-2503061223/10000000000) (-1236798879/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-66785793/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-144594931/5000000000) := imul_px (-66785793/2000000000) (-144594931/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-520937997/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-147160829/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2699903889/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1603186827/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-199676501/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-187938973/2500000000) := imul_px (-199676501/2500000000) (-187938973/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2287879649/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1125839837/5000000000) := imul_px (-2287879649/10000000000) (-1125839837/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-920290999/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-167549901/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (5150303/125000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (47734699/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1469300621/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1515825077/10000000000) := imul_nn (1469300621/10000000000) (1515825077/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1774375439/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1729768677/10000000000) := imul_px (-1774375439/10000000000) (-1729768677/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-371281377/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (175425869/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1362351199/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-775074697/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2190616689/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1108962661/5000000000) := imul_nn (2190616689/10000000000) (1108962661/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (195008059/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (237095939/10000000000) := imul_nn (195008059/10000000000) (237095939/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (113708457/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2393351191/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-58367157/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-268989379/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp183 rp184 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (70880483/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (29506011/250000000) := imul_nn (70880483/625000000) (29506011/250000000) hp16 hc16 (by norm_num)
  have hi16 : (443930283/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (908439893/5000000000) := imul_nn (443930283/2500000000) (908439893/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (9229447/31250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3573591631/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (76047249/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (319725257/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-72637781/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-536753391/10000000000) := imul_px (-72637781/1250000000) (-536753391/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1972353063/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (250646683/1250000000) := imul_nn (1972353063/10000000000) (250646683/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (296540099/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (18980239/62500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (516146211/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (821018623/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp189 rp190 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-887940147/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1737377233/10000000000) := imul_px (-887940147/5000000000) (-1737377233/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (11701499/125000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (61315563/625000000) := imul_nn (11701499/125000000) (61315563/625000000) hp18 hs18 (by norm_num)
  have hS18 : (298220249/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1299461007/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (140674039/400000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (8530247/20000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-947225921/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-465781991/2500000000) := imul_px (-947225921/5000000000) (-465781991/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-127968501/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-11733871/250000000) := imul_px (-127968501/2500000000) (-11733871/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-81125709/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-563666957/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3004976971/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (189788433/500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp195 rp196 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-271662733/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1043323969/10000000000) := imul_px (-271662733/2500000000) (-1043323969/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1577653027/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-61531307/400000000) := imul_px (-1577653027/10000000000) (-61531307/400000000) hp20 hs20 (by norm_num)
  have hS20 : (-596165569/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-803495463/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (178415493/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (451497197/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp198 rp199 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (130105691/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (169344549/10000000000) := imul_nn (130105691/10000000000) (169344549/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-23036097/125000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1817959451/10000000000) := imul_px (-23036097/125000000) (-1817959451/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-450911317/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1437646377/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-51945477/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (219763267/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (35333706284328130763/819200000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2848197/524288) (2859067/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11147/2048) (5435/524288) (by norm_num) hx22
  have hc22r : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42184393/62500000) := cos_encl2 _ (11147/2048) (isub (412169683/625000000) (42184393/62500000) (imul_nn (6671929647/10000000000) (6672288161/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-77214719/10000000000) (77214719/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3689479997/5000000000) := sin_encl2 _ (11147/2048) (iadd (-1879423991/2500000000) (-3689479997/5000000000) (imul_py (-744852809/1000000000) (-1862031967/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-34583937/5000000000) (34583937/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (42184393/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3689479997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (586538823/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1215198213/10000000000) := imul_nn (586538823/5000000000) (1215198213/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-84594107/625000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1312580319/10000000000) := imul_px (-84594107/625000000) (-1312580319/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1081478939/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-55612041/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-221133691/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-174610757/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp204 rp205 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (17920917191137661393/409600000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6347159/1048576) (6368873/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6209/1024) (10857/1048576) (by norm_num) hx23
  have hc23r : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4891087921/5000000000) := cos_encl2 _ (6209/1024) (isub (9736520381/10000000000) (4891087921/5000000000) (imul_nn (4879543269/5000000000) (1951921937/2000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-22566157/10000000000) (22566157/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2078285549/10000000000) := sin_encl2 _ (6209/1024) (iadd (-570126299/2500000000) (-2078285549/10000000000) (imul_py (-1089726893/5000000000) (-2179336959/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-10105141/1000000000) (10105141/1000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4891087921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2078285549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (13198991/78125000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (68732553/400000000) := imul_nn (13198991/78125000) (68732553/400000000) hp23 hc23 (by norm_num)
  have hi23 : (-200294069/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-180310969/5000000000) := imul_px (-200294069/5000000000) (-180310969/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (607991909/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1495865661/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1084828833/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1233675723/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp207 rp208 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (36328333334696568431/819200000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (50491/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (767/2048) (1403/131072) (by norm_num) hx24
  have hc24r : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168252609/1250000000) := cos_encl2 _ (767/2048) (isub (9267173053/10000000000) (1168252609/1250000000) (imul_nn (74450643/80000000) (186137271/200000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-19578661/5000000000) (19578661/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878901203/5000000000) := sin_encl2 _ (767/2048) (iadd (444793843/1250000000) (1878901203/5000000000) (imul_nn (3657971789/10000000000) (3658181361/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-19924209/2000000000) (19924209/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1168252609/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1878901203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (24535199/156250000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (200424709/1250000000) := imul_nn (24535199/156250000) (200424709/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (150733939/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (322343151/5000000000) := imul_nn (150733939/2500000000) (322343151/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (435648929/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3099263333/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-156672191/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-588989421/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2813847/16777216) := rpow_mid 25 (by norm_num) rp253 rp254 h1 h2
  have hx25r : (4599371194257200417/102400000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (4599371194257200417/102400000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (978353/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1933/2048) (11343/1048576) (by norm_num) hx25
  have hc25r : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5954367267/10000000000) := cos_encl2 _ (1933/2048) (isub (577881869/1000000000) (5954367267/10000000000) (imul_nn (5866421347/10000000000) (586676461/1000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-87602657/10000000000) (87602657/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8161678077/10000000000) := sin_encl2 _ (1933/2048) (iadd (8034276473/10000000000) (8161678077/10000000000) (imul_nn (8097740363/10000000000) (8098214187/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6346389/1000000000) (6346389/1000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5954367267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8161678077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (119637737/1250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (998656659/10000000000) := imul_nn (119637737/1250000000) (998656659/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1330656257/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (342215797/2500000000) := imul_nn (1330656257/10000000000) (342215797/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (3135346541/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (512239999/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-236065653/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (779873767/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (679617/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (688323/4194304) := rpow_mid 26 (by norm_num) rp255 rp256 h1 h2
  have hx26r : (37243301526112758447/819200000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (93152238118597895171/2048000000000000000) := imul_nn (37243301526112758447/819200000000000000) (93152238118597895171/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1552639/1048576) (1575681/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3055/2048) (11521/1048576) (by norm_num) hx26
  have hc26r : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (899675869/10000000000) := cos_encl2 _ (3055/2048) (isub (340284791/5000000000) (899675869/10000000000) (imul_nn (395049439/5000000000) (790146573/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-6845581/625000000) (6845581/625000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2494354027/2500000000) := sin_encl2 _ (3055/2048) (iadd (77808213/78125000) (2494354027/2500000000) (imul_nn (2492033207/2500000000) (623045909/625000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-2170391/2500000000) (2170391/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (899675869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2494354027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (27568737/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (1476449/100000000) := imul_nn (27568737/2500000000) (1476449/100000000) hp26 hc26 (by norm_num)
  have hi26 : (403440737/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1637383697/10000000000) := imul_nn (403440737/2500000000) (1637383697/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3245621489/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1061391223/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (275539459/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (302157183/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1330879/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2696253/16777216) := rpow_mid 27 (by norm_num) rp257 rp258 h1 h2
  have hx27r : (4709338901910585313/102400000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (94231271835955502339/2048000000000000000) := imul_nn (4709338901910585313/102400000000000000) (94231271835955502339/2048000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (263069/131072) (265955/131072) hx27r (by norm_num)
  have hd27 := dtrig _ (4133/2048) (1443/131072) (by norm_num) hx27
  have hc27r : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2112766521/5000000000) := cos_encl2 _ (4133/2048) (isub (-22121601/50000000) (-2112766521/5000000000) (imul_py (-2162528837/5000000000) (-270299723/625000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-49631263/5000000000) (49631263/5000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4531963583/5000000000) := sin_encl2 _ (4133/2048) (iadd (8968149771/10000000000) (4531963583/5000000000) (imul_nn (9015765267/10000000000) (901631167/1000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-5951937/1250000000) (5951937/1250000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-22121601/50000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2112766521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8968149771/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (4531963583/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-711028971/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-134078817/2000000000) := imul_px (-711028971/10000000000) (-134078817/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (1422825121/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (291331301/2000000000) := imul_nn (1422825121/10000000000) (291331301/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (1267296259/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3575170807/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (175032651/625000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3873913969/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2608231/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (330301/2097152) := rpow_mid 28 (by norm_num) rp259 rp260 h1 h2
  have hx28r : (19045214877900971599/409600000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (11908882393805623683/256000000000000000) := imul_nn (19045214877900971599/409600000000000000) (11908882393805623683/256000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2636963/1048576) (2660189/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (5173/2048) (11613/1048576) (by norm_num) hx28
  have hc28r : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2024787721/2500000000) := cos_encl2 _ (5173/2048) (isub (-4113788591/5000000000) (-2024787721/2500000000) (imul_py (-8163614363/10000000000) (-8163113703/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-63962819/10000000000) (63962819/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1466456411/2500000000) := sin_encl2 _ (5173/2048) (iadd (710580883/1250000000) (1466456411/2500000000) (imul_nn (721882407/1250000000) (1443853363/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2825381/312500000) (2825381/312500000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4113788591/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2024787721/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (710580883/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1466456411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-16198021/125000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-31477893/250000000) := imul_px (-16198021/125000000) (-31477893/250000000) hp28 hc28 (by norm_num)
  have hi28 : (11046881/125000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (923866309/10000000000) := imul_nn (11046881/125000000) (923866309/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (619375419/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (2316055087/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (14391691/39062500) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2398890139/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-1031368281/10000000000) (-273396181/5000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (25704909347/5000000000) (33489583967/5000000000) hT hI28 (by norm_num)
  have e3 := icmul (-113386147/31250000) (-220345251/62500000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (14094883373/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (7794283853/2500000000) := iadd (14094883373/10000000000) (7794283853/2500000000) (iadd (50378450413/10000000000) (16608093893/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8642676287/5000000000) (3233316943/1000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-2136511531/10000000000) (-1626261083/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (77328167/31250000) (6467064163/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-1391328599/2000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (9724667521/10000000000) := isub (-1391328599/2000000000) (9724667521/10000000000) (isub (18911613657/10000000000) (34469680961/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (138945387/2500000000) (577054499/10000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (6165864097/5000000000) (3224397173/2500000000) hT hi28 (by norm_num)
  have hY := iadd (6443754871/5000000000) (13474643191/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1809053197/1000000000) (-8784760617/5000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-6428269/156250000) (-78018597/2000000000) hM hi28 (by norm_num)
  have hYI := isub (-3540087797/2000000000) (-8579056009/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-975714455843/5000000000) (-243693724349/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (3052406311/2000000000) (16359901429/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (122735439677/5000000000) (63218572983/2500000000) hw hr28 (by norm_num)
  have g2 := imul_nn (1348782771/10000000000) (60457447/400000000) hwi hi28 (by norm_num)
  have hZ := iadd (1974557297/80000000) (254385728107/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-264998027/1250000000) (-384333277/2000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-2816967853/156250000) (-172291556693/10000000000) hw hi28 (by norm_num)
  have hZI := isub (170171572477/10000000000) (178364276207/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1011518013/1250000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (25490480923/10000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2128876027/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (764229323/400000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1011518013/1250000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2128876027/10000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (71/128) (143/256) (28591/2048) (330301/2097152) (1011518013/1250000000) (2128876027/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (57155/4096) ≤ t) (h4 : t ≤ (28591/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57155/4096) ≤ t ∧ t ≤ (28591/2048) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp209 rp210 h1 h2
  have hx2r : (3961682710485044517/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9908885519707402447/1024000000000000000) := imul_nn (3961682710485044517/409600000000000000) (9908885519707402447/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3553377/1048576) (3558303/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6945/2048) (2463/1048576) (by norm_num) hx2
  have hc2r : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936896399/2000000000) := cos_encl2 _ (6945/2048) (isub (-9696109451/10000000000) (-1936896399/2000000000) (imul_py (-969030909/1000000000) (-2422570589/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-5800361/10000000000) (5800361/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2446626231/10000000000) := sin_encl2 _ (6945/2048) (iadd (-2492156177/10000000000) (-2446626231/10000000000) (imul_py (-2469394611/10000000000) (-2469387797/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380783/5000000000) (11380783/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9696109451/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1936896399/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2492156177/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2446626231/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6583307129/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6557630047/10000000000) := imul_px (-6583307129/10000000000) (-6557630047/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-84604189/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1656678147/10000000000) := imul_px (-84604189/500000000) (-1656678147/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3416692871/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3442369953/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-84604189/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1656678147/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp211 rp212 h1 h2
  have hx3r : (6279118535877255859/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31410423945335350409/2048000000000000000) := imul_nn (6279118535877255859/409600000000000000) (31410423945335350409/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1448831/524288) (1452673/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5667/2048) (1921/524288) (by norm_num) hx3
  have hc3r : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2323357583/2500000000) := cos_encl2 _ (5667/2048) (isub (-4660149737/5000000000) (-2323357583/2500000000) (imul_py (-465344807/500000000) (-4653416833/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-6701667/5000000000) (6701667/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3692199071/10000000000) := sin_encl2 _ (5667/2048) (iadd (1811986633/5000000000) (3692199071/10000000000) (imul_nn (365807389/1000000000) (3658098447/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-2131289/625000000) (2131289/625000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4660149737/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2323357583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1811986633/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3692199071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2522801259/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2504754953/5000000000) := imul_px (-2522801259/5000000000) (-2504754953/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (976729223/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1998795101/10000000000) := imul_nn (976729223/5000000000) (1998795101/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1628909647/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1567139953/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (130687333/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (171058477/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp213 rp214 h1 h2
  have hx4r : (7923365420975404449/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1981777103940211049/102400000000000000) := imul_nn (7923365420975404449/409600000000000000) (1981777103940211049/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (259159/524288) (264105/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (511/1024) (2473/524288) (by norm_num) hx4
  have hc4r : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (550192299/625000000) := cos_encl2 _ (511/1024) (isub (1094729023/1250000000) (550192299/625000000) (imul_nn (2195101411/2500000000) (2195125831/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1128673/500000000) (1128673/500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4827099481/10000000000) := sin_encl2 _ (511/1024) (iadd (4744213199/10000000000) (4827099481/10000000000) (imul_nn (119640743/250000000) (59821037/125000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41416521/10000000000) (41416521/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1094729023/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (550192299/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4744213199/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4827099481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (50193531/125000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4058146211/10000000000) := imul_nn (50193531/125000000) (4058146211/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2175230649/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1112626639/5000000000) := imul_nn (2175230649/10000000000) (1112626639/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2386572833/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1245503129/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (487321063/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (320921279/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp215 rp216 h1 h2
  have hx5r : (18397484777023531977/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4601543935442879909/204800000000000000) := imul_nn (18397484777023531977/819200000000000000) (4601543935442879909/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1891793/524288) (1897519/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7401/2048) (2863/524288) (by norm_num) hx5
  have hc5r : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776166667/2000000000) := cos_encl2 _ (7401/2048) (isub (-8930639849/10000000000) (-1776166667/2000000000) (imul_py (-1781160597/2000000000) (-8905670199/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-97019/39062500) (97019/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4499560377/10000000000) := sin_encl2 _ (7401/2048) (iadd (-2298446363/5000000000) (-4499560377/10000000000) (imul_py (-4548260459/10000000000) (-1137048161/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48632267/10000000000) (48632267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8930639849/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1776166667/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2298446363/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4499560377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3634481423/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1795779097/5000000000) := imul_px (-3634481423/10000000000) (-1795779097/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-233848323/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1819697807/10000000000) := imul_px (-233848323/1250000000) (-1819697807/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-124790859/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-4299031/39062500) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (565818731/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (29906897/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp217 rp218 h1 h2
  have hx6r : (20481602492735220151/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10245638996944953299/409600000000000000) := imul_nn (20481602492735220151/819200000000000000) (10245638996944953299/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (201595/32768) (201989/32768) hx6r (by norm_num)
  have hd6 := dtrig _ (3153/512) (197/32768) (by norm_num) hx6
  have hc6r : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964746611/5000000000) := cos_encl2 _ (3153/512) (isub (247858131/250000000) (4964746611/5000000000) (imul_nn (1240227447/1250000000) (4960999443/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-117099/156250000) (117099/156250000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1186897327/10000000000) := sin_encl2 _ (3153/512) (iadd (-326555309/2500000000) (-1186897327/10000000000) (imul_py (-623285273/5000000000) (-1246548017/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5965069/1000000000) (5965069/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (247858131/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4964746611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-326555309/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1186897327/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (723740561/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1824848623/5000000000) := imul_nn (723740561/2000000000) (1824848623/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-480116351/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-216607211/5000000000) := imul_px (-480116351/10000000000) (-216607211/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (474158843/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (254914531/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4285119/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (314458003/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp219 rp220 h1 h2
  have hx7r : (22243698913840606349/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13908879267916482141/512000000000000000) := imul_nn (22243698913840606349/819200000000000000) (13908879267916482141/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1059171/524288) (1066141/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (4151/2048) (3485/524288) (by norm_num) hx7
  have hc7r : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4344359807/10000000000) := cos_encl2 _ (4151/2048) (isub (-4463811957/10000000000) (-4344359807/10000000000) (imul_py (-4404134531/10000000000) (-4404037233/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29838713/5000000000) (29838713/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503612741/5000000000) := sin_encl2 _ (4151/2048) (iadd (1789695521/2000000000) (4503612741/5000000000) (imul_nn (2244438093/2500000000) (1795590143/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-29274767/10000000000) (29274767/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4463811957/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4344359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1789695521/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4503612741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-752678617/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1453978457/10000000000) := imul_px (-752678617/5000000000) (-1453978457/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (598978641/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3037558967/10000000000) := imul_nn (598978641/2000000000) (3037558967/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (865436981/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1095166853/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (616119117/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (335201697/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp221 rp222 h1 h2
  have hx8r : (23770096262931517331/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59453313118193665657/2048000000000000000) := imul_nn (23770096262931517331/819200000000000000) (59453313118193665657/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4071695/1048576) (4086513/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7967/2048) (7409/1048576) (by norm_num) hx8
  have hc8r : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1819633631/2500000000) := cos_encl2 _ (7967/2048) (isub (-7374892873/10000000000) (-1819633631/2500000000) (imul_py (-7326805147/10000000000) (-29306489/40000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-24043863/5000000000) (24043863/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3376894017/5000000000) := sin_encl2 _ (7967/2048) (iadd (-685749701/1000000000) (-3376894017/5000000000) (imul_py (-6805727467/10000000000) (-6805557577/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-51769543/10000000000) (51769543/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7374892873/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1819633631/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-685749701/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3376894017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-461663493/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-225972529/1000000000) := imul_px (-461663493/2000000000) (-225972529/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-536593561/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1048405113/5000000000) := imul_px (-536593561/2500000000) (-1048405113/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-360720121/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1164558437/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (934221341/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (156900843/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp223 rp224 h1 h2
  have hx9r : (6279118535879907851/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62820847890645340601/2048000000000000000) := imul_nn (6279118535879907851/204800000000000000) (62820847890645340601/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5795325/1048576) (5810691/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5667/1024) (7683/1048576) (by norm_num) hx9
  have hc9r : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7373554033/10000000000) := cos_encl2 _ (5667/1024) (isub (5682481/7812500) (7373554033/10000000000) (imul_nn (7323466561/10000000000) (457728947/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-49890881/10000000000) (49890881/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3377632309/5000000000) := sin_encl2 _ (5667/1024) (iadd (-6862769527/10000000000) (-3377632309/5000000000) (imul_py (-3404554231/5000000000) (-6808925683/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-10732213/2000000000) (10732213/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5682481/7812500) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7373554033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6862769527/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3377632309/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (105671117/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (540235641/2500000000) := imul_nn (105671117/500000000) (540235641/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-80449947/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1962821009/10000000000) := imul_px (-80449947/400000000) (-1962821009/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (20954433/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (996384127/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-538513667/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-141522853/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp225 rp226 h1 h2
  have hx10r : (2632085019800424041/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32916605196909136179/1024000000000000000) := imul_nn (2632085019800424041/81920000000000000) (32916605196909136179/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (374349/524288) (382387/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (739/1024) (4019/524288) (by norm_num) hx10
  have hc10r : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7557613837/10000000000) := cos_encl2 _ (739/1024) (isub (7456107779/10000000000) (7557613837/10000000000) (imul_nn (3753375263/5000000000) (750697109/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-50642747/10000000000) (50642747/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6664011093/10000000000) := sin_encl2 _ (739/1024) (iadd (6548725599/10000000000) (6664011093/10000000000) (imul_nn (6606271293/10000000000) (6606465399/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-28772847/5000000000) (28772847/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7456107779/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7557613837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6548725599/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6664011093/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1020896981/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (104414589/500000000) := imul_nn (1020896981/5000000000) (104414589/500000000) hp10 hc10 (by norm_num)
  have hi10 : (896657397/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (184137479/1000000000) := imul_nn (896657397/5000000000) (184137479/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (1356167909/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3084675907/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (35814373/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (45350421/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp227 rp228 h1 h2
  have hx11r : (13705170431673734027/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68558223744603728433/2048000000000000000) := imul_nn (13705170431673734027/409600000000000000) (68558223744603728433/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2143017/1048576) (2159831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2101/1024) (8407/1048576) (by norm_num) hx11
  have hc11r : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4555089713/10000000000) := cos_encl2 _ (2101/1024) (isub (-4697397493/10000000000) (-4555089713/10000000000) (imul_py (-92526359/200000000) (-578271157/1250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-71079543/10000000000) (71079543/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4451298439/5000000000) := sin_encl2 _ (2101/1024) (iadd (1765625711/2000000000) (4451298439/5000000000) (imul_nn (1773044049/2000000000) (2216376297/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3709169/1000000000) (3709169/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4697397493/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4555089713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1765625711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4451298439/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-2461343/20000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1182260933/10000000000) := imul_px (-2461343/20000000) (-1182260933/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (286414543/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2332391983/10000000000) := imul_nn (286414543/1250000000) (2332391983/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (740832159/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (951207487/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (751900951/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (866538127/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp229 rp230 h1 h2
  have hx12r : (28404967913715917153/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (71045966024114239763/2048000000000000000) := imul_nn (28404967913715917153/819200000000000000) (71045966024114239763/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3415981/1048576) (3433555/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6689/2048) (8787/1048576) (by norm_num) hx12
  have hc12r : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1238977123/1250000000) := cos_encl2 _ (6689/2048) (isub (-4966490497/5000000000) (-1238977123/1250000000) (imul_py (-9922573189/10000000000) (-9922224789/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-2081561/2000000000) (2081561/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158796729/10000000000) := sin_encl2 _ (6689/2048) (iadd (-1325141401/10000000000) (-1158796729/10000000000) (imul_py (-124199087/1000000000) (-62097363/500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-83150531/10000000000) (83150531/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4966490497/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1238977123/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1325141401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1158796729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2478882419/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2449703833/10000000000) := imul_px (-2478882419/10000000000) (-2449703833/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-330703313/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-35799551/1250000000) := imul_px (-330703313/10000000000) (-35799551/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-997218101/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-547288859/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2676900491/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (31797561/100000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp231 rp232 h1 h2
  have hx13r : (29319936105132107169/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7333446707920833613/204800000000000000) := imul_nn (29319936105132107169/819200000000000000) (7333446707920833613/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1146795/262144) (1151317/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8977/2048) (2261/262144) (by norm_num) hx13
  have hc13r : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-630012163/2000000000) := cos_encl2 _ (8977/2048) (isub (-3313424807/10000000000) (-630012163/2000000000) (imul_py (-807950729/2500000000) (-1615841353/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-81621891/10000000000) (81621891/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4717573867/5000000000) := sin_encl2 _ (8977/2048) (iadd (-9491248529/10000000000) (-4717573867/5000000000) (imul_py (-946337413/1000000000) (-9463022133/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-27874399/10000000000) (27874399/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3313424807/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-630012163/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9491248529/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4717573867/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-39537169/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-372130761/5000000000) := imul_px (-39537169/500000000) (-372130761/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2265070849/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2229232331/10000000000) := imul_px (-2265070849/10000000000) (-2229232331/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1787961481/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1291550381/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (205914821/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (950523769/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp233 rp234 h1 h2
  have hx14r : (377088304185266149/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9431661013881925229/256000000000000000) := imul_nn (377088304185266149/10240000000000000) (9431661013881925229/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1417963/262144) (1422613/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1387/256) (2325/262144) (by norm_num) hx14
  have hc14r : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3276134049/5000000000) := cos_encl2 _ (1387/256) (isub (3208491223/5000000000) (3276134049/5000000000) (imul_nn (1296899549/2000000000) (6484752799/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-67515299/10000000000) (67515299/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888635837/2500000000) := sin_encl2 _ (1387/256) (iadd (-3834935759/5000000000) (-1888635837/2500000000) (imul_py (-1522471427/2000000000) (-7612057731/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-57514383/10000000000) (57514383/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3208491223/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3276134049/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3834935759/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1888635837/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1454231597/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (750139509/5000000000) := imul_nn (1454231597/10000000000) (750139509/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1756177729/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-856014157/5000000000) := imul_px (-1756177729/10000000000) (-856014157/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-83432471/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (208728637/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1344348087/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-152300909/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp235 rp236 h1 h2
  have hx15r : (30955721848788628801/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (302444778514604869/8000000000000000) := imul_nn (30955721848788628801/819200000000000000) (302444778514604869/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (92935/1048576) (111865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (25/256) (9465/1048576) (by norm_num) hx15
  have hc15r : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2490288783/2500000000) := cos_encl2 _ (25/256) (isub (9943147753/10000000000) (2490288783/2500000000) (imul_nn (9951948717/10000000000) (1244044271/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-2200241/2500000000) (2200241/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (532423117/5000000000) := sin_encl2 _ (25/256) (iadd (177027223/2000000000) (532423117/5000000000) (imul_nn (974971313/10000000000) (243752759/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44917599/5000000000) (44917599/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9943147753/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2490288783/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (177027223/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (532423117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2167565857/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (109729347/500000000) := imul_nn (2167565857/10000000000) (109729347/500000000) hp15 hc15 (by norm_num)
  have hi15 : (2411951/125000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (234601069/10000000000) := imul_nn (2411951/125000000) (234601069/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1833835973/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2403315577/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1151392007/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-131725869/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp237 rp238 h1 h2
  have hx16r : (15846730841956101451/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19817771039395791879/512000000000000000) := imul_nn (15846730841956101451/409600000000000000) (19817771039395791879/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (518621/524288) (528419/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2045/2048) (4899/524288) (by norm_num) hx16
  have hc16r : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5493897353/10000000000) := cos_encl2 _ (2045/2048) (isub (5336553219/10000000000) (5493897353/10000000000) (imul_nn (5415107079/10000000000) (5415343493/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-3927693/500000000) (3927693/500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2114346939/2500000000) := sin_encl2 _ (2045/2048) (iadd (8355817713/10000000000) (2114346939/2500000000) (imul_nn (840641923/1000000000) (8406786239/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-50601517/10000000000) (50601517/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5336553219/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5493897353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8355817713/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2114346939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (560935709/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1167527063/10000000000) := imul_nn (560935709/5000000000) (1167527063/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (351318639/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (112331789/625000000) := imul_nn (351318639/2000000000) (112331789/625000000) hp16 hs16 (by norm_num)
  have hS16 : (2955707391/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (44635533/125000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (151300297/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (317601287/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp239 rp240 h1 h2
  have hx17r : (8096615433973964989/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (81004402719936860601/2048000000000000000) := imul_nn (8096615433973964989/204800000000000000) (81004402719936860601/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (962141/524288) (972195/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1889/1024) (5027/524288) (by norm_num) hx17
  have hc17r : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-653185083/2500000000) := cos_encl2 _ (1889/1024) (isub (-2797479591/10000000000) (-653185083/2500000000) (imul_py (-2705172137/10000000000) (-1352523893/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46153727/5000000000) (46153727/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (386123569/400000000) := sin_encl2 _ (1889/1024) (iadd (4800385501/5000000000) (386123569/400000000) (imul_nn (4813354423/5000000000) (9627151381/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-6484461/2500000000) (6484461/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-2797479591/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-653185083/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4800385501/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (386123569/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-114941299/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-265422937/5000000000) := imul_px (-114941299/2000000000) (-265422937/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1950645311/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1983104037/10000000000) := imul_nn (1950645311/10000000000) (1983104037/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (37203139/156250000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1519998383/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2555846499/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (650701837/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp241 rp242 h1 h2
  have hx18r : (4129979945562538193/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4131930946501742123/102400000000000000) := imul_nn (4129979945562538193/102400000000000000) (4131930946501742123/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1380133/524288) (1390299/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5411/2048) (5083/524288) (by norm_num) hx18
  have hc18r : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8731357387/10000000000) := cos_encl2 _ (5411/2048) (isub (-2206161611/2500000000) (-8731357387/10000000000) (imul_py (-8778208191/10000000000) (-219444891/250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-46438253/10000000000) (46438253/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (974999347/2000000000) := sin_encl2 _ (5411/2048) (iadd (4704561233/10000000000) (974999347/2000000000) (imul_nn (1197416607/2500000000) (239494577/500000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-17021039/2000000000) (17021039/2000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2206161611/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8731357387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4704561233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (974999347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-877971323/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1717871537/10000000000) := imul_px (-877971323/5000000000) (-1717871537/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (462805007/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (970034859/10000000000) := imul_nn (462805007/5000000000) (970034859/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (2500233/40000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1322125229/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3481456513/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1055886011/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp243 rp244 h1 h2
  have hx19r : (33657881970840819069/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10523056856671662947/256000000000000000) := imul_nn (33657881970840819069/819200000000000000) (10523056856671662947/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (887925/262144) (893067/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6957/2048) (2571/262144) (by norm_num) hx19
  have hc19r : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4825216561/5000000000) := cos_encl2 _ (6957/2048) (isub (-9700448969/10000000000) (-4825216561/5000000000) (imul_py (-9675673719/10000000000) (-2418802093/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-99101/40000000) (99101/40000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-607778637/2500000000) := sin_encl2 _ (6957/2048) (iadd (-131051303/500000000) (-607778637/2500000000) (imul_py (-2526131051/10000000000) (-2526009557/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-94895009/10000000000) (94895009/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9700448969/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4825216561/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-131051303/500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-607778637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-374557399/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1841821587/10000000000) := imul_px (-374557399/2000000000) (-1841821587/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-506020241/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-463987387/10000000000) := imul_px (-506020241/10000000000) (-463987387/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-249545749/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-259848179/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (185964767/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3759556657/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp245 rp246 h1 h2
  have hx20r : (34244215618984903119/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85650981433207774217/2048000000000000000) := imul_nn (34244215618984903119/819200000000000000) (85650981433207774217/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4302207/1048576) (4322945/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8423/2048) (10369/1048576) (by norm_num) hx20
  have hc20r : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2780588507/5000000000) := cos_encl2 _ (8423/2048) (isub (-5724727107/10000000000) (-2780588507/5000000000) (imul_py (-2821545007/5000000000) (-5642814107/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-81637093/10000000000) (81637093/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8199430387/10000000000) := sin_encl2 _ (8423/2048) (iadd (-8311439103/10000000000) (-8199430387/10000000000) (imul_py (-4127818283/5000000000) (-2063808231/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-55802537/10000000000) (55802537/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5724727107/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2780588507/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8311439103/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8199430387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-53700453/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-64449133/625000000) := imul_px (-53700453/500000000) (-64449133/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-779649469/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-60815463/400000000) := imul_px (-779649469/5000000000) (-60815463/400000000) hp20 hs20 (by norm_num)
  have hS20 : (-464347561/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-775441243/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (708068667/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1119585041/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp247 rp248 h1 h2
  have hx21r : (34801935985605680311/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (544037131356100207/12800000000000000) := imul_nn (34801935985605680311/819200000000000000) (544037131356100207/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5016089/1048576) (5037543/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4909/1024) (10727/1048576) (by norm_num) hx21
  have hc21r : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (916620121/10000000000) := cos_encl2 _ (4909/1024) (isub (712656271/10000000000) (916620121/10000000000) (imul_nn (814616881/10000000000) (814659511/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-10196061/1000000000) (10196061/1000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9957905701/10000000000) := sin_encl2 _ (4909/1024) (iadd (-4987547637/5000000000) (-9957905701/10000000000) (imul_py (-4983380627/5000000000) (-9966239721/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-416701/500000000) (416701/500000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (712656271/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (916620121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4987547637/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9957905701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (16070947/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (16734251/1000000000) := imul_nn (16070947/1250000000) (16734251/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-182110063/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1796467461/10000000000) := imul_px (-182110063/1000000000) (-1796467461/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2193170229/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-172942497/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-12655103/312500000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (442702621/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp249 rp250 h1 h2
  have hx22r : (35333706284328130763/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88375994783993258883/2048000000000000000) := imul_nn (35333706284328130763/819200000000000000) (88375994783993258883/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2848197/524288) (2859067/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11147/2048) (5435/524288) (by norm_num) hx22
  have hc22r : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (42184393/62500000) := cos_encl2 _ (11147/2048) (isub (412169683/625000000) (42184393/62500000) (imul_nn (6671929647/10000000000) (6672288161/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-77214719/10000000000) (77214719/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3689479997/5000000000) := sin_encl2 _ (11147/2048) (iadd (-1879423991/2500000000) (-3689479997/5000000000) (imul_py (-744852809/1000000000) (-1862031967/2500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-34583937/5000000000) (34583937/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (412169683/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (42184393/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1879423991/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3689479997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1158998463/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1200613569/10000000000) := imul_nn (1158998463/10000000000) (1200613569/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-4178941/31250000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-324206709/2500000000) := imul_px (-4178941/31250000) (-324206709/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-517085883/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-182926407/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-54444513/312500000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-170824843/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1455585/8388608) := rpow_mid 23 (by norm_num) rp251 rp252 h1 h2
  have hx23r : (17920917191137661393/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89646915127655973777/2048000000000000000) := imul_nn (17920917191137661393/409600000000000000) (89646915127655973777/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6347159/1048576) (6368873/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6209/1024) (10857/1048576) (by norm_num) hx23
  have hc23r : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4891087921/5000000000) := cos_encl2 _ (6209/1024) (isub (9736520381/10000000000) (4891087921/5000000000) (imul_nn (4879543269/5000000000) (1951921937/2000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-22566157/10000000000) (22566157/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2078285549/10000000000) := sin_encl2 _ (6209/1024) (iadd (-570126299/2500000000) (-2078285549/10000000000) (imul_py (-1089726893/5000000000) (-2179336959/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-10105141/1000000000) (10105141/1000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9736520381/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4891087921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-570126299/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2078285549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (834452347/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (424348963/2500000000) := imul_nn (834452347/5000000000) (424348963/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-9892789/250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-356232039/10000000000) := imul_px (-9892789/250000000) (-356232039/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (4958851/78125000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (302893889/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-267241997/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-605178127/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1421389/8388608) := rpow_mid 24 (by norm_num) rp261 rp262 h1 h2
  have hx24r : (36328333334696568431/819200000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90863737063503770213/2048000000000000000) := imul_nn (36328333334696568431/819200000000000000) (90863737063503770213/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (47685/131072) (50491/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (767/2048) (1403/131072) (by norm_num) hx24
  have hc24r : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168252609/1250000000) := cos_encl2 _ (767/2048) (isub (9267173053/10000000000) (1168252609/1250000000) (imul_nn (74450643/80000000) (186137271/200000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-19578661/5000000000) (19578661/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878901203/5000000000) := sin_encl2 _ (767/2048) (iadd (444793843/1250000000) (1878901203/5000000000) (imul_nn (3657971789/10000000000) (3658181361/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-19924209/2000000000) (19924209/2000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9267173053/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1168252609/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (444793843/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1878901203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (48464987/312500000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (395903923/2500000000) := imul_nn (48464987/312500000) (395903923/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (23819879/400000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (31836623/500000000) := imul_nn (23819879/400000000) (31836623/500000000) hp24 hs24 (by norm_num)
  have hS24 : (68300391/312500000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3098085137/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1542439001/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-286811897/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (43417/262144) := rpow_mid 25 (by norm_num) rp263 rp264 h1 h2
  have hx25r : (4599371194257200417/102400000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (92030878708832409509/2048000000000000000) := imul_nn (4599371194257200417/102400000000000000) (92030878708832409509/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (978353/1048576) (1001039/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1933/2048) (11343/1048576) (by norm_num) hx25
  have hc25r : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5954367267/10000000000) := cos_encl2 _ (1933/2048) (isub (577881869/1000000000) (5954367267/10000000000) (imul_nn (5866421347/10000000000) (586676461/1000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-87602657/10000000000) (87602657/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8161678077/10000000000) := sin_encl2 _ (1933/2048) (iadd (8034276473/10000000000) (8161678077/10000000000) (imul_nn (8097740363/10000000000) (8098214187/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6346389/1000000000) (6346389/1000000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (577881869/1000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5954367267/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8034276473/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8161678077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (189028557/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (986178451/10000000000) := imul_nn (189028557/2000000000) (986178451/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1314029537/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1351759251/10000000000) := imul_nn (1314029537/10000000000) (1351759251/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3130755297/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1021065897/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-28551183/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (778135457/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2718473/16777216) := rpow_mid 26 (by norm_num) rp265 rp266 h1 h2
  have hx26r : (37243301526112758447/819200000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (93152238118597895171/2048000000000000000) := imul_nn (37243301526112758447/819200000000000000) (93152238118597895171/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1552639/1048576) (1575681/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3055/2048) (11521/1048576) (by norm_num) hx26
  have hc26r : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (899675869/10000000000) := cos_encl2 _ (3055/2048) (isub (340284791/5000000000) (899675869/10000000000) (imul_nn (395049439/5000000000) (790146573/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-6845581/625000000) (6845581/625000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2494354027/2500000000) := sin_encl2 _ (3055/2048) (iadd (77808213/78125000) (2494354027/2500000000) (imul_nn (2492033207/2500000000) (623045909/625000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-2170391/2500000000) (2170391/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (340284791/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (899675869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (77808213/78125000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2494354027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (2722009/250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (18222217/1250000000) := imul_nn (2722009/250000000) (18222217/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (1593354557/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (808338413/5000000000) := imul_nn (1593354557/10000000000) (808338413/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3239635657/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1057510331/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1364945093/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2394812283/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1867166679/10000000000) (-1417340599/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (74399411/39062500) (16716327633/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (35386117/125000000) (236888821/625000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (20009971897/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (35805535803/10000000000) := iadd (20009971897/10000000000) (35805535803/10000000000) (iadd (17179082537/10000000000) (32015314667/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5650676757/1250000000) (59053277097/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-105708511/1000000000) (-298581739/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (20713609241/5000000000) (10508399369/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (1884490029/5000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (747325749/400000000) := isub (1884490029/5000000000) (747325749/400000000) (isub (22901288767/5000000000) (60110362207/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-16086801/2500000000) (-47635157/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (2223344231/1000000000) (22569534733/10000000000) hT hi26 (by norm_num)
  have hY := iadd (11084547553/5000000000) (2815237447/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1519301019/10000000000) (2035122681/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-89201407/1250000000) (-348546309/5000000000) hM hi26 (by norm_num)
  have hYI := isub (2216393637/10000000000) (2748733937/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-39028486681/200000000) (-487386304289/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8176088333/5000000000) (4362640381/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-1422371107/500000000) (-5306679627/2500000000) hw hr26 (by norm_num)
  have g2 := imul_nn (32568519/125000000) (1410595921/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-1292097031/500000000) (-9202763333/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (11127693/625000000) (3974849/156250000) hwi hr26 (by norm_num)
  have g4 := imul_py (-2464705077/78125000) (-310631675583/10000000000) hw hi26 (by norm_num)
  have hZI := isub (310809718671/10000000000) (4933385003/156250000) g3 g4 (by norm_num)
  have hPR2 : (541637211/625000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (12330998089/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (847699521/2500000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (9293461659/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (541637211/625000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (847699521/2500000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (143/256) (9/16) (28591/2048) (2718473/16777216) (541637211/625000000) (847699521/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt267.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt267.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt267.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt267.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6629296369/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6607209/10000000) := imul_px (-6629296369/10000000000) (-6607209/10000000) hp2 hc2 (by norm_num)
  have hi2 : (-68840951/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1700295301/10000000000) := imul_px (-68840951/400000000) (-1700295301/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3370703631/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3392791/10000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-68840951/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1700295301/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt268.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt268.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt268.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt268.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-255905869/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5088650019/10000000000) := imul_px (-255905869/500000000) (-5088650019/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (490083597/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1988338141/10000000000) := imul_nn (490083597/2500000000) (1988338141/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1747413749/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1695859019/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (239310613/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7201071/250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt269.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt269.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt269.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt269.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1017732183/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4104173119/10000000000) := imul_nn (1017732183/2500000000) (4104173119/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (878167/3906250) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2280405883/10000000000) := imul_nn (878167/3906250) (2280405883/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2323514983/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (24083141/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2487418133/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2568448723/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt270.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt270.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt270.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt270.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1841817023/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-912597819/2500000000) := imul_px (-1841817023/5000000000) (-912597819/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1924835317/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1893283563/10000000000) := imul_px (-1924835317/10000000000) (-1893283563/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1360119063/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-155259647/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17580713/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (16879129/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt271.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt271.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt271.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt271.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3700919323/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3729657783/10000000000) := imul_nn (3700919323/10000000000) (3729657783/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-446828339/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-420540421/10000000000) := imul_px (-446828339/10000000000) (-420540421/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (117040013/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2487580607/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (115754477/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (254624739/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt167.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt167.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt167.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt167.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1558414153/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-305250383/2000000000) := imul_px (-1558414153/10000000000) (-305250383/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (95462981/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (772110161/2500000000) := imul_nn (95462981/312500000) (772110161/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (782386107/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (240332173/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3170569869/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3343065383/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt272.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt272.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt272.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt272.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2335420671/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2300461717/10000000000) := imul_px (-2335420671/10000000000) (-2300461717/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2215228447/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2180365417/10000000000) := imul_px (-2215228447/10000000000) (-2180365417/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-388258641/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-53565321/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (477670711/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (581349983/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt273.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt273.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt273.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt273.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1098734029/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1115957477/5000000000) := imul_nn (1098734029/5000000000) (1115957477/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-254038297/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-249755849/1250000000) := imul_px (-254038297/1250000000) (-249755849/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (322216747/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (892781929/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-538482477/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-417673413/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt274.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt274.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt274.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt274.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1041810473/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (211720807/1000000000) := imul_nn (1041810473/5000000000) (211720807/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (93703893/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (953702487/5000000000) := imul_nn (93703893/500000000) (953702487/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (68201361/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3009989999/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (398556453/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (268014537/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt275.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt275.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt275.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt275.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-257125423/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1253877387/10000000000) := imul_px (-257125423/2000000000) (-1253877387/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1173006787/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2378830483/10000000000) := imul_nn (1173006787/5000000000) (2378830483/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (57697093/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (439028153/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (39289081/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3450888631/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt276.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt276.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt276.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt276.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-159169897/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-50381607/200000000) := imul_px (-159169897/625000000) (-50381607/200000000) hp12 hc12 (by norm_num)
  have hi12 : (-90615107/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-337147899/10000000000) := imul_px (-90615107/2500000000) (-337147899/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1104291027/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-381483869/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (695166513/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (778435183/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt277.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt277.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt277.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt277.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-775433911/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-373705381/5000000000) := imul_px (-775433911/10000000000) (-373705381/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1170294563/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-144411807/625000000) := imul_px (-1170294563/5000000000) (-144411807/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-939862469/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3020757/20000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (220038463/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (40157591/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt278.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt278.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt278.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt278.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1530208529/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (781114989/5000000000) := imul_nn (1530208529/10000000000) (781114989/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-892612659/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1752927677/10000000000) := imul_px (-892612659/5000000000) (-1752927677/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-349516409/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (25925739/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-168143549/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-949775857/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt279.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt279.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt279.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt279.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (279409689/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2261379631/10000000000) := imul_nn (279409689/1250000000) (2261379631/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (59665603/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (261905089/10000000000) := imul_nn (59665603/2500000000) (261905089/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1885761103/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2313231109/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-55324299/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-42991923/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt280.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt280.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt280.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt280.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (571110329/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (586160253/5000000000) := imul_nn (571110329/5000000000) (586160253/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (918052333/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (186715107/1000000000) := imul_nn (918052333/5000000000) (186715107/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (3027981761/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (697110323/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (364809343/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (589640151/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt281.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt281.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt281.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt281.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-612111627/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-586162927/10000000000) := imul_px (-612111627/10000000000) (-586162927/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2011217833/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2039370269/10000000000) := imul_nn (2011217833/10000000000) (2039370269/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1207935067/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (181211793/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2740836519/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3218650571/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt282.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt282.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt282.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt282.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-228236507/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1795945097/10000000000) := imul_px (-228236507/1250000000) (-1795945097/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (939636237/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (48420433/500000000) := imul_nn (939636237/10000000000) (48420433/500000000) hp18 hs18 (by norm_num)
  have hS18 : (294989039/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1103443591/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (920118189/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4187059231/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt283.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt283.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt283.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt283.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-964336407/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1901270717/10000000000) := imul_px (-964336407/5000000000) (-1901270717/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-542810401/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-517377553/10000000000) := imul_px (-542810401/10000000000) (-517377553/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-83668421/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-398913563/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (627532471/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1834840839/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt284.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt284.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt284.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt284.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-67572667/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-42089801/400000000) := imul_px (-67572667/625000000) (-42089801/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-325105539/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-319156451/2000000000) := imul_px (-325105539/2000000000) (-319156451/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2363142/9765625) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1850072151/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (75606733/500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2073899423/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt285.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt285.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt285.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt285.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (169836707/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (7663931/400000000) := imul_nn (169836707/10000000000) (7663931/400000000) hp21 hc21 (by norm_num)
  have hi21 : (-942080969/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-464994297/2500000000) := imul_px (-942080969/5000000000) (-464994297/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2250020701/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-414618469/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-186013639/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (42784447/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt286.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt286.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt286.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt286.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (122987557/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (251822681/2000000000) := imul_nn (122987557/1000000000) (251822681/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-340258661/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1331639171/10000000000) := imul_px (-340258661/2500000000) (-1331639171/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1020145131/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-399360471/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-866530961/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-139714617/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (179400211/10000000000) (462253263/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-3025004369/1250000000) (-624153221/400000000) hT hI22 (by norm_num)
  have e3 := icmul (1352863127/500000000) (2770049491/1000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (3036627799/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (784932353/625000000) := iadd (3036627799/10000000000) (784932353/625000000) (iadd (-24020634741/10000000000) (-7570788631/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-222578853/156250000) (-223010063/400000000) hT hS22 (by norm_num)
  have f2 := imul_nx (125524851/2500000000) (196323421/2500000000) hM hI22 (by norm_num)
  have f3 := icmul (-3742845271/1250000000) (-14648030881/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (7132860743/5000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (23865411189/10000000000) := isub (7132860743/5000000000) (23865411189/10000000000) (isub (-3757585069/2500000000) (-6077350979/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-285267881/5000000000) (-276241583/5000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-3801028173/2000000000) (-290473141/156250000) hT hi22 (by norm_num)
  have hY := iadd (-19575676627/10000000000) (-1914276419/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (214620193/125000000) (8790969331/5000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (598197283/10000000000) (77089853/1250000000) hM hi22 (by norm_num)
  have hYI := isub (2069112077/1250000000) (16983741379/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976178752259/5000000000) (-1951398088931/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6543960571/5000000000) (2836385727/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-24582395053/1000000000) (-59999420923/2500000000) hw hr22 (by norm_num)
  have g2 := imul_px (-96510481/500000000) (-348567769/2000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-4955083203/200000000) (-241740522537/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1609651447/10000000000) (892832823/5000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (259855813343/10000000000) (265722620113/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-132056484333/5000000000) (-258070147697/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5834773583/5000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (4286214433/2000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1193355721/2500000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (14611424443/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5834773583/5000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1193355721/2500000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (35/64) (141/256) (114391/8192) (1547223/8388608) (5834773583/5000000000) (1193355721/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3312567841/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3301488741/5000000000) := imul_px (-3312567841/5000000000) (-3301488741/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-108579711/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-858174663/5000000000) := imul_px (-108579711/625000000) (-858174663/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1687432159/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1698511259/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-108579711/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-858174663/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt287.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt287.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt287.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt287.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5125935057/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5096178473/10000000000) := imul_px (-5125935057/10000000000) (-5096178473/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (387995859/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (30762417/156250000) := imul_nn (387995859/2000000000) (30762417/156250000) hp3 hs3 (by norm_num)
  have hS3 : (-1751070739/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-339831191/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (202703919/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (126222681/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt288.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt288.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt288.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt288.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1014957407/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4093063479/10000000000) := imul_nn (1014957407/2500000000) (4093063479/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (567013739/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (143770083/625000000) := imul_nn (567013739/2500000000) (143770083/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2308758889/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (598476881/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (19766071/80000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (255276669/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt289.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt289.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt289.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt289.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-459184387/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3639937873/10000000000) := imul_px (-459184387/1250000000) (-3639937873/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1944779167/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-239084627/1250000000) := imul_px (-1944779167/10000000000) (-239084627/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1364716207/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1246030349/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (131494927/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (320044837/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt290.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt290.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt290.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt290.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (925859079/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (373209409/1000000000) := imul_nn (925859079/2500000000) (373209409/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-425154069/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-99665689/2500000000) := imul_px (-425154069/10000000000) (-99665689/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2338720109/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2486063741/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (100825639/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (120713459/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt291.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt291.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt291.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt291.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-789061933/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-772737883/5000000000) := imul_px (-789061933/5000000000) (-772737883/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (608966711/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1539359771/5000000000) := imul_nn (608966711/2000000000) (1539359771/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (760596243/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (37623519/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1572829597/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (166007323/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt292.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt292.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt292.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt292.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-144953911/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-456860499/2000000000) := imul_px (-144953911/625000000) (-456860499/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1116079959/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1098634511/5000000000) := imul_px (-1116079959/5000000000) (-1098634511/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1558666333/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-33592863/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (228374819/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (561438719/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt293.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt293.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt293.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt293.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (442466127/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2246450713/10000000000) := imul_nn (442466127/2000000000) (2246450713/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-251979347/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1981968827/10000000000) := imul_px (-251979347/1250000000) (-1981968827/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (326832151/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (902736193/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2204671/20000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-859091389/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt294.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt294.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt294.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt294.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1034337457/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1051242529/5000000000) := imul_nn (1034337457/5000000000) (1051242529/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (378057551/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (192389797/1000000000) := imul_nn (378057551/2000000000) (192389797/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (170146201/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3005221251/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (157590451/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1064806581/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt295.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt295.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt295.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt295.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1303874467/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1272462711/10000000000) := imul_px (-1303874467/10000000000) (-1272462711/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (73003403/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1184376267/5000000000) := imul_nn (73003403/312500000) (1184376267/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1418464749/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (86637927/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3124061151/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (686711823/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt296.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt296.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt296.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt296.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-508790741/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2516226959/10000000000) := imul_px (-508790741/2000000000) (-2516226959/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-382134953/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-357026257/10000000000) := imul_px (-382134953/10000000000) (-357026257/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-281372239/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-783468419/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1370963099/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1538266429/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt297.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt297.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt297.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt297.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-754969831/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-181734579/2500000000) := imul_px (-754969831/10000000000) (-181734579/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-469431751/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-463444391/2000000000) := imul_px (-469431751/2000000000) (-463444391/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1880458787/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-302081347/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (394767443/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (759310903/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt298.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt298.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt298.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt298.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (386459777/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (315514863/2000000000) := imul_nn (386459777/2500000000) (315514863/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-442856053/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-869706771/5000000000) := imul_px (-442856053/2500000000) (-869706771/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-334619679/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3358379/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1376656769/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-980102639/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt299.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt299.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt299.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt299.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (279092539/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2259080483/10000000000) := imul_nn (279092539/1250000000) (2259080483/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (64779063/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (3539361/125000000) := imul_nn (64779063/2500000000) (3539361/125000000) hp15 hs15 (by norm_num)
  have hS15 : (1898120633/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2326248063/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1117540517/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-696953759/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt300.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt300.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt300.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt300.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (8796127/78125000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1156001139/10000000000) := imul_nn (8796127/78125000) (1156001139/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (461550527/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (234656423/1250000000) := imul_nn (461550527/2500000000) (234656423/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (3024024889/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1741124601/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (728661591/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9442381/80000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt301.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt301.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt301.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt301.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-631073681/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-151182011/2500000000) := imul_px (-631073681/10000000000) (-151182011/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2005477671/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1016910643/5000000000) := imul_nn (2005477671/10000000000) (1016910643/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (299118901/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1438760579/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1367069631/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3214118911/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt302.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt302.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt302.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt302.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1834493173/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1804887317/10000000000) := imul_px (-1834493173/10000000000) (-1804887317/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (923109971/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (951250943/10000000000) := imul_nn (923109971/10000000000) (951250943/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (111691607/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1072633841/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3657249233/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2082684927/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt303.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt303.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt303.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt303.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1923762773/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-474045561/2500000000) := imul_px (-1923762773/10000000000) (-474045561/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-560728753/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-133736297/2500000000) := imul_px (-560728753/10000000000) (-133736297/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-682652369/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-823548403/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (19353253/62500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1815212333/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt304.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt304.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt304.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt304.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-532334243/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-517799459/5000000000) := imul_px (-532334243/5000000000) (-517799459/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1636435389/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-803289457/5000000000) := imul_px (-1636435389/10000000000) (-803289457/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-303746653/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1859147321/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1460085091/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (252980719/1250000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt305.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt305.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt305.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt305.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (4732681/250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (210495457/10000000000) := imul_nn (4732681/250000000) (210495457/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1882258577/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-37159631/200000000) := imul_px (-1882258577/10000000000) (-37159631/200000000) hp21 hs21 (by norm_num)
  have hS21 : (-17505203/78125000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-206081483/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-211086743/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (82932101/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt306.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt306.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt306.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt306.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1243509961/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (254591423/2000000000) := imul_nn (1243509961/10000000000) (254591423/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-337070849/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1318729753/10000000000) := imul_px (-337070849/2500000000) (-1318729753/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-997156023/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-375694749/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-885228441/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1152865551/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179336159427121706273/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179378488599142058823/4096000000000000000) := imul_nn (179336159427121706273/4096000000000000000) (179378488599142058823/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1594917/262144) (1597659/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12471/2048) (1371/262144) (by norm_num) hx23
  have hc23r : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9822811207/10000000000) := cos_encl2 _ (12471/2048) (isub (9802529311/10000000000) (9822811207/10000000000) (imul_nn (4906301579/5000000000) (122659217/125000000) pt307.1 hd23.1 (by norm_num)) (imul_nx (-10073847/10000000000) (10073847/10000000000) pt307.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1874837713/10000000000) := sin_encl2 _ (12471/2048) (iadd (-1977504309/10000000000) (-1874837713/10000000000) (imul_py (-1926184183/10000000000) (-1926157839/10000000000) pt307.2 hd23.1 (by norm_num)) (imul_px (-25660063/5000000000) (25660063/5000000000) pt307.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9802529311/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9822811207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1977504309/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1874837713/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (871552653/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (442060041/2500000000) := imul_nn (871552653/5000000000) (442060041/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-177988891/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-16669369/500000000) := imul_px (-177988891/5000000000) (-16669369/500000000) hp23 hs23 (by norm_num)
  have hS23 : (745949283/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (278509083/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-265804333/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1486252931/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-315498571/5000000000) (-83773601/2500000000) hM hS23 (by norm_num)
  have e2 := imul_px (-2970000017/1000000000) (-5188414277/2500000000) hT hI23 (by norm_num)
  have e3 := icmul (20045711019/5000000000) (10167380943/2500000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (4880212363/5000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (979038613/500000000) := iadd (4880212363/5000000000) (979038613/500000000) (iadd (-473921833/156250000) (-2636093939/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5208122829/5000000000) (1215608683/625000000) hT hS23 (by norm_num)
  have f2 := imul_nx (667652683/10000000000) (240885177/2500000000) hM hI23 (by norm_num)
  have f3 := icmul (-4093744493/5000000000) (-383395487/500000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (1712061469/1000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (26969575231/10000000000) := isub (1712061469/1000000000) (26969575231/10000000000) (isub (189054099/200000000) (3756417249/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-32049353/400000000) (-391517793/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-2485978141/5000000000) (-4655336399/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-5773190107/10000000000) (-1087674397/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4868055641/2000000000) (24697082897/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (74881931/5000000000) (161302433/10000000000) hM hi23 (by norm_num)
  have hYI := isub (6044743943/2500000000) (4909463807/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-976639037431/5000000000) (-61009951313/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (13091011047/10000000000) (110822469/78125000) hT h2s (by norm_num)
  have g1 := imul_py (-43173309293/1250000000) (-340309663527/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-50496431/1000000000) (-436437787/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-172945719327/5000000000) (-170373050657/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2281901081/10000000000) (1254148741/5000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (6508783303/1000000000) (8691544959/1250000000) hw hi23 (by norm_num)
  have hZI := isub (-67250458591/10000000000) (-15644883887/2500000000) g3 g4 (by norm_num)
  have hPR2 : (11226380867/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (21232779991/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (460329409/1000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (7326674949/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11226380867/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (460329409/1000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (35/64) (141/256) (57209/4096) (94379/524288) (11226380867/10000000000) (460329409/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (28591/2048) ≤ t) (h4 : t ≤ (114391/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28591/2048) ≤ t ∧ t ≤ (114391/8192) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2r : (9908885519681384637/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39644899565767181047/4096000000000000000) := imul_nn (9908885519681384637/1024000000000000000) (39644899565767181047/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3558149/1048576) (3560699/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (869/256) (1275/1048576) (by norm_num) hx2
  have hc2r : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209845269/1250000000) := cos_encl2 _ (869/256) (isub (-9684855069/10000000000) (-1209845269/1250000000) (imul_py (-968181219/1000000000) (-9681805031/10000000000) pt267.1 hd2.1 (by norm_num)) (imul_nx (-3042879/10000000000) (3042879/10000000000) pt267.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490726993/10000000000) := sin_encl2 _ (869/256) (iadd (-628568437/2500000000) (-2490726993/10000000000) (imul_py (-156406331/625000000) (-500499889/2000000000) pt267.2 hd2.1 (by norm_num)) (imul_nx (-2943113/2500000000) (2943113/2500000000) pt267.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9684855069/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1209845269/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-628568437/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2490726993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6611371219/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6589343587/10000000000) := imul_px (-6611371219/10000000000) (-6589343587/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-214546281/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-67827913/400000000) := imul_px (-214546281/1250000000) (-67827913/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3388628781/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3410656413/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-214546281/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-67827913/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp86 rp87 h1 h2
  have hx3r : (15705211972641643099/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125671358313135464609/8192000000000000000) := imul_nn (15705211972641643099/1024000000000000000) (125671358313135464609/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1452565/524288) (1454571/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2839/1024) (1003/524288) (by norm_num) hx3
  have hc3r : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2329872563/2500000000) := cos_encl2 _ (2839/1024) (isub (-466665613/500000000) (-2329872563/2500000000) (imul_py (-932640979/1000000000) (-4663196361/5000000000) pt268.1 hd3.1 (by norm_num)) (imul_px (-690247/1000000000) (690247/1000000000) pt268.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (226618737/625000000) := sin_encl2 _ (2839/1024) (iadd (7012127/19531250) (226618737/625000000) (imul_nn (1804025553/5000000000) (360805771/1000000000) pt268.2 hd3.1 (by norm_num)) (imul_nx (-8921041/5000000000) (8921041/5000000000) pt268.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-466665613/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2329872563/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7012127/19531250) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (226618737/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5096199927/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2533429729/5000000000) := imul_px (-5096199927/10000000000) (-2533429729/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (390387973/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1979823427/10000000000) := imul_nn (390387973/2000000000) (1979823427/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-853785573/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-331240609/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (235569617/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (142062801/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4r : (19817771039376064089/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7928979913148357249/409600000000000000) := imul_nn (19817771039376064089/1024000000000000000) (7928979913148357249/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (527863/1048576) (533001/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (259/512) (2569/1048576) (by norm_num) hx4
  have hc4r : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4379727723/5000000000) := cos_encl2 _ (259/512) (isub (1747137177/2000000000) (4379727723/5000000000) (imul_nn (4373778769/5000000000) (8747583793/10000000000) pt269.1 hd4.1 (by norm_num)) (imul_px (-11871653/10000000000) (11871653/10000000000) pt269.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2433512567/5000000000) := sin_encl2 _ (259/512) (iadd (150754613/312500000) (2433512567/5000000000) (imul_nn (4845579103/10000000000) (4845593647/10000000000) pt269.2 hd4.1 (by norm_num)) (imul_px (-21431487/10000000000) (21431487/10000000000) pt269.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1747137177/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4379727723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (150754613/312500000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2433512567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (809788749/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1020502057/2500000000) := imul_nn (809788749/2000000000) (1020502057/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2235966651/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1134045191/5000000000) := imul_nn (2235966651/10000000000) (1134045191/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2341372599/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2425805183/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (617884067/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (159513499/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (46015439354376677697/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18410521224135094109/819200000000000000) := imul_nn (46015439354376677697/2048000000000000000) (18410521224135094109/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1897355/524288) (1900149/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7417/2048) (1397/524288) (by norm_num) hx5
  have hc5r : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8857662629/10000000000) := cos_encl2 _ (7417/2048) (isub (-8882302441/10000000000) (-8857662629/10000000000) (imul_py (-221749957/250000000) (-886996679/1000000000) pt270.1 hd5.1 (by norm_num)) (imul_nx (-12304161/10000000000) (12304161/10000000000) pt270.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-918809289/2000000000) := sin_encl2 _ (7417/2048) (iadd (-4641332233/10000000000) (-918809289/2000000000) (imul_py (-18037881/39062500) (-2308840571/5000000000) pt270.2 hd5.1 (by norm_num)) (imul_nx (-23634697/10000000000) (23634697/10000000000) pt270.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8882302441/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8857662629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4641332233/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-918809289/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-915137101/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3627513807/10000000000) := imul_px (-915137101/2500000000) (-3627513807/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1912772213/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1881418113/10000000000) := imul_px (-1912772213/10000000000) (-1881418113/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-263835161/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-75106789/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (111752811/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (670797871/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp92 rp93 h1 h2
  have hx6r : (51228194984672616511/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (40992231488913649499/1638400000000000000) := imul_nn (51228194984672616511/2048000000000000000) (40992231488913649499/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6463279/1048576) (6469841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6315/1024) (3281/1048576) (by norm_num) hx6
  have hc6r : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4968099611/5000000000) := cos_encl2 _ (6315/1024) (isub (9928895569/10000000000) (4968099611/5000000000) (imul_nn (9932523083/10000000000) (2483142927/2500000000) pt271.1 hd6.1 (by norm_num)) (imul_nx (-1813757/5000000000) (1813757/5000000000) pt271.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-564116853/5000000000) := sin_encl2 _ (6315/1024) (iadd (-47615901/400000000) (-564116853/5000000000) (imul_py (-579659227/5000000000) (-1159312777/10000000000) pt271.2 hd6.1 (by norm_num)) (imul_px (-31079071/10000000000) (31079071/10000000000) pt271.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9928895569/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4968099611/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-47615901/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-564116853/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3675107013/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1851822333/5000000000) := imul_nn (3675107013/10000000000) (1851822333/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-443711861/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-417607333/10000000000) := imul_px (-443711861/10000000000) (-417607333/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (294491401/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1250968021/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57526097/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (126595269/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (55635517071613749989/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55648651965172057941/2048000000000000000) := imul_nn (55635517071613749989/2048000000000000000) (55648651965172057941/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2131553/1048576) (2138527/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2085/1024) (3487/1048576) (by norm_num) hx7
  have hc7r : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4457491849/10000000000) := cos_encl2 _ (2085/1024) (isub (-564619253/1250000000) (-4457491849/10000000000) (imul_py (-4487235343/10000000000) (-448721053/1000000000) pt167.1 hd7.1 (by norm_num)) (imul_px (-29718681/10000000000) (29718681/10000000000) pt167.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790325681/2000000000) := sin_encl2 _ (2085/1024) (iadd (8921734723/10000000000) (1790325681/2000000000) (imul_nn (1117082107/1250000000) (279272071/312500000) pt167.2 hd7.1 (by norm_num)) (imul_nx (-14922133/10000000000) (14922133/10000000000) pt167.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-564619253/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4457491849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8921734723/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1790325681/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-3866533/25000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1514694521/10000000000) := imul_px (-3866533/25000000) (-1514694521/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3031683099/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1532526851/5000000000) := imul_nn (3031683099/10000000000) (1532526851/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (101164751/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (987241521/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3146735293/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (41478053/125000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (59453313118141458491/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (237869397394400042257/8192000000000000000) := imul_nn (59453313118141458491/2048000000000000000) (237869397394400042257/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1021503/262144) (1023425/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (1997/512) (961/262144) (by norm_num) hx8
  have hc8r : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7231363761/10000000000) := cos_encl2 _ (1997/512) (isub (-7281859281/10000000000) (-7231363761/10000000000) (imul_py (-3628317951/5000000000) (-362829357/500000000) pt272.1 hd8.1 (by norm_num)) (imul_nx (-25223379/10000000000) (25223379/10000000000) pt272.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6853848229/10000000000) := sin_encl2 _ (1997/512) (iadd (-3453549509/5000000000) (-6853848229/10000000000) (imul_py (-6880496741/10000000000) (-3440225253/5000000000) pt272.2 hd8.1 (by norm_num)) (imul_nx (-26602277/10000000000) (26602277/10000000000) pt272.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7281859281/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7231363761/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3453549509/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6853848229/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-463305533/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-570462753/2500000000) := imul_px (-463305533/2000000000) (-570462753/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2197307767/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-216272629/1000000000) := imul_px (-2197307767/10000000000) (-216272629/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1507209657/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1294609491/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (474713763/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (23110359/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp98 rp99 h1 h2
  have hx9r : (15705211972648276211/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251342716626169464401/8192000000000000000) := imul_nn (15705211972648276211/512000000000000000) (251342716626169464401/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1452565/262144) (1454571/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (2839/512) (1003/262144) (by norm_num) hx9
  have hc9r : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3711067009/5000000000) := cos_encl2 _ (2839/512) (isub (7370579669/10000000000) (3711067009/5000000000) (imul_nn (7396329773/10000000000) (3698191957/5000000000) pt273.1 hd9.1 (by norm_num)) (imul_nx (-3218763/1250000000) (3218763/1250000000) pt273.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268067843/400000000) := sin_encl2 _ (2839/512) (iadd (-84479307/125000000) (-268067843/400000000) (imul_py (-6730044949/10000000000) (-3364997843/5000000000) pt273.2 hd9.1 (by norm_num)) (imul_px (-28299611/10000000000) (28299611/10000000000) pt273.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7370579669/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3711067009/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-84479307/125000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-268067843/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2178687973/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2212840709/10000000000) := imul_nn (2178687973/10000000000) (2212840709/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2014938013/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1934542/9765625) := imul_px (-2014938013/10000000000) (-1934542/9765625) hp9 hs9 (by norm_num)
  have hS9 : (167869579/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (459115609/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1065510487/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-412726529/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (6583321039376600801/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131697505686391976379/4096000000000000000) := imul_nn (6583321039376600801/204800000000000000) (131697505686391976379/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (382221/524288) (386291/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1501/2048) (2035/524288) (by norm_num) hx10
  have hc10r : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7458273853/10000000000) := cos_encl2 _ (1501/2048) (isub (7406281257/10000000000) (7458273853/10000000000) (imul_nn (7432249561/10000000000) (7432305549/10000000000) pt274.1 hd10.1 (by norm_num)) (imul_px (-1623019/625000000) (1623019/625000000) pt274.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6719201977/10000000000) := sin_encl2 _ (1501/2048) (iadd (3330727633/5000000000) (6719201977/10000000000) (imul_nn (3345151711/5000000000) (6690353821/10000000000) pt274.2 hd10.1 (by norm_num)) (imul_px (-7212039/2500000000) (7212039/2500000000) pt274.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7406281257/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7458273853/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3330727633/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6719201977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2064963997/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (209825033/1000000000) := imul_nn (2064963997/10000000000) (209825033/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (92864859/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (945162919/5000000000) := imul_nn (92864859/500000000) (945162919/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2736442313/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (754120387/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (791786693/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (53243639/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp102 rp103 h1 h2
  have hx11r : (34279111872275717747/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274297638150780493833/8192000000000000000) := imul_nn (34279111872275717747/1024000000000000000) (274297638150780493833/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (539955/262144) (542157/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4227/2048) (1101/262144) (by norm_num) hx11
  have hc11r : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1174288829/2500000000) := cos_encl2 _ (4227/2048) (isub (-4771187081/10000000000) (-1174288829/2500000000) (imul_py (-4734192077/10000000000) (-59176879/125000000) pt275.1 hd11.1 (by norm_num)) (imul_px (-9248751/2500000000) (9248751/2500000000) pt275.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828255981/10000000000) := sin_encl2 _ (4227/2048) (iadd (549275703/625000000) (8828255981/10000000000) (imul_nn (8808294769/10000000000) (440418623/500000000) pt275.2 hd11.1 (by norm_num)) (imul_nx (-19883521/10000000000) (19883521/10000000000) pt275.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4771187081/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1174288829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (549275703/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8828255981/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-254728229/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-38818357/312500000) := imul_px (-254728229/2000000000) (-38818357/312500000) hp11 hc11 (by norm_num)
  have hi11 : (2324141571/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1178326259/5000000000) := imul_nn (2324141571/10000000000) (1178326259/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (91425073/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (443573531/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (389491033/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1710762649/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp104 rp105 h1 h2
  have hx12r : (71045966024061918233/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284250956576001259163/8192000000000000000) := imul_nn (71045966024061918233/2048000000000000000) (284250956576001259163/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (429193/131072) (430327/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (6715/2048) (567/131072) (by norm_num) hx12
  have hc12r : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618749793/625000000) := cos_encl2 _ (6715/2048) (isub (-2477980929/2500000000) (-618749793/625000000) (imul_py (-4953003273/5000000000) (-4952956929/5000000000) pt276.1 hd12.1 (by norm_num)) (imul_nx (-591717/1000000000) (591717/1000000000) pt276.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264998541/2000000000) := sin_encl2 _ (6715/2048) (iadd (-1410709633/10000000000) (-264998541/2000000000) (imul_py (-1367857569/10000000000) (-1367844769/10000000000) pt276.2 hd12.1 (by norm_num)) (imul_nx (-1339127/312500000) (1339127/312500000) pt276.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2477980929/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-618749793/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1410709633/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-264998541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2522118169/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-311843299/1250000000) := imul_px (-2522118169/10000000000) (-311843299/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-358959219/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-166945549/5000000000) := imul_px (-358959219/10000000000) (-166945549/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1059317001/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-180113067/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (551393809/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (15438171/50000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (73334467079155986009/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29340712194948483013/819200000000000000) := imul_nn (73334467079155986009/2048000000000000000) (29340712194948483013/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1151235/262144) (1153533/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9003/2048) (1149/262144) (by norm_num) hx13
  have hc13r : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3069720051/10000000000) := cos_encl2 _ (9003/2048) (isub (-1576530249/5000000000) (-3069720051/10000000000) (imul_py (-3111405219/10000000000) (-311137533/1000000000) pt277.1 hd13.1 (by norm_num)) (imul_nx (-41655279/10000000000) (41655279/10000000000) pt277.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9489910323/10000000000) := sin_encl2 _ (9003/2048) (iadd (-148707449/156250000) (-9489910323/10000000000) (imul_py (-380145567/400000000) (-2375886971/2500000000) pt277.2 hd13.1 (by norm_num)) (imul_nx (-13637561/10000000000) (13637561/10000000000) pt277.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1576530249/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3069720051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-148707449/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9489910323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-191925827/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-184989923/2500000000) := imul_px (-191925827/2500000000) (-184989923/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1158627441/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2287554243/10000000000) := imul_px (-1158627441/5000000000) (-2287554243/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1827020309/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-36510299/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (439714163/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (800079957/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp108 rp109 h1 h2
  have hx14r : (943166101387537789/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37735550874015155429/1024000000000000000) := imul_nn (943166101387537789/25600000000000000) (37735550874015155429/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5689703/1048576) (5699225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5561/1024) (4761/1048576) (by norm_num) hx14
  have hc14r : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (413440987/625000000) := cos_encl2 _ (5561/1024) (isub (51145423/78125000) (413440987/625000000) (imul_nn (131616021/200000000) (3290434443/5000000000) pt278.1 hd14.1 (by norm_num)) (imul_nx (-17093453/5000000000) (17093453/5000000000) pt278.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749946227/1000000000) := sin_encl2 _ (5561/1024) (iadd (-7559300009/10000000000) (-749946227/1000000000) (imul_py (-3764709973/5000000000) (-7529342333/10000000000) pt278.2 hd14.1 (by norm_num)) (imul_px (-29880063/10000000000) (29880063/10000000000) pt278.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (51145423/78125000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (413440987/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7559300009/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-749946227/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1514515119/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1546208083/10000000000) := imul_nn (1514515119/10000000000) (1546208083/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1766916431/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1734950119/10000000000) := imul_px (-1766916431/10000000000) (-1734950119/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-31250519/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (85796123/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-331800567/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-467435081/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp110 rp111 h1 h2
  have hx15r : (77425863299686439161/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1210064728728067069/32000000000000000) := imul_nn (77425863299686439161/2048000000000000000) (1210064728728067069/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (55711/524288) (60513/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (227/2048) (2401/524288) (by norm_num) hx15
  have hc15r : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971850541/5000000000) := cos_encl2 _ (227/2048) (isub (9933465717/10000000000) (4971850541/5000000000) (imul_nn (993853129/1000000000) (9938635509/10000000000) pt279.1 hd15.1 (by norm_num)) (imul_px (-5065573/10000000000) (5065573/10000000000) pt279.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1151644719/10000000000) := sin_encl2 _ (227/2048) (iadd (530302139/5000000000) (1151644719/10000000000) (imul_nn (553059349/5000000000) (1106130299/10000000000) pt279.2 hd15.1 (by norm_num)) (imul_px (-2275721/500000000) (2275721/500000000) pt279.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9933465717/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4971850541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (530302139/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1151644719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2211757107/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2237583689/10000000000) := imul_nn (2211757107/10000000000) (2237583689/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (236151119/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (129574563/5000000000) := imul_nn (236151119/10000000000) (129574563/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1899251917/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (580844953/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1091051149/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-168930259/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp112 rp113 h1 h2
  have hx16r : (39635542078765365811/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79289799131458292079/2048000000000000000) := imul_nn (39635542078765365811/1024000000000000000) (79289799131458292079/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (528203/524288) (533173/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (2073/2048) (2485/524288) (by norm_num) hx16
  have hc16r : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5340097781/10000000000) := cos_encl2 _ (2073/2048) (isub (5259651551/10000000000) (5340097781/10000000000) (imul_nn (5299844899/10000000000) (5299904433/10000000000) pt280.1 hd16.1 (by norm_num)) (imul_px (-10048337/2500000000) (10048337/2500000000) pt280.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126289107/2500000000) := sin_encl2 _ (2073/2048) (iadd (8454820607/10000000000) (2126289107/2500000000) (imul_nn (847994089/1000000000) (1696007229/2000000000) pt280.2 hd16.1 (by norm_num)) (imul_px (-25120283/10000000000) (25120283/10000000000) pt280.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5259651551/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5340097781/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8454820607/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2126289107/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1129916423/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (231938497/2000000000) := imul_nn (1129916423/10000000000) (231938497/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1816325771/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1847038461/10000000000) := imul_nn (1816325771/10000000000) (1847038461/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (151458417/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3483072297/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (362637311/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (46852697/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp114 rp115 h1 h2
  have hx17r : (20251100679971099029/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324094107640036984401/8192000000000000000) := imul_nn (20251100679971099029/512000000000000000) (324094107640036984401/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1943673/1048576) (1953671/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1903/1024) (4999/1048576) (by norm_num) hx17
  have hc17r : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-139539407/500000000) := cos_encl2 _ (1903/1024) (isub (-1441126237/5000000000) (-139539407/500000000) (imul_py (-113461457/400000000) (-2836504189/10000000000) pt281.1 hd17.1 (by norm_num)) (imul_px (-45716049/10000000000) (45716049/10000000000) pt281.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9602790973/10000000000) := sin_encl2 _ (1903/1024) (iadd (1196954511/1250000000) (9602790973/10000000000) (imul_nn (9589159043/10000000000) (4794634009/5000000000) pt281.2 hd17.1 (by norm_num)) (imul_nx (-2704591/2000000000) (2704591/2000000000) pt281.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1441126237/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-139539407/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1196954511/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9602790973/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-605374489/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-579711443/10000000000) := imul_px (-605374489/10000000000) (-579711443/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1989081773/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (201692417/1000000000) := imul_nn (1989081773/10000000000) (201692417/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2423793851/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1451680427/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (542871279/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (637648319/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp116 rp117 h1 h2
  have hx18r : (10329827366247793673/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16531625787880129523/409600000000000000) := imul_nn (10329827366247793673/256000000000000000) (16531625787880129523/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (347573/131072) (348875/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5441/2048) (651/131072) (by norm_num) hx18
  have hc18r : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8824170259/10000000000) := cos_encl2 _ (5441/2048) (isub (-1774115453/2000000000) (-8824170259/10000000000) (imul_py (-4423714163/5000000000) (-4423659599/5000000000) pt282.1 hd18.1 (by norm_num)) (imul_px (-23148939/10000000000) (23148939/10000000000) pt282.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2352369027/5000000000) := sin_encl2 _ (5441/2048) (iadd (923358977/2000000000) (2352369027/5000000000) (imul_nn (186429509/400000000) (2330397607/5000000000) pt282.2 hd18.1 (by norm_num)) (imul_nx (-1098571/250000000) (1098571/250000000) pt282.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1774115453/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8824170259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (923358977/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2352369027/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-902696379/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-355156367/2000000000) := imul_px (-902696379/5000000000) (-355156367/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (232271711/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (239384083/2500000000) := imul_nn (232271711/2500000000) (239384083/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (618401093/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1127579019/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3643443239/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4145777927/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp118 rp119 h1 h2
  have hx19r : (84184454853320781909/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42102164908241341547/1024000000000000000) := imul_nn (84184454853320781909/2048000000000000000) (42102164908241341547/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (893013/262144) (895659/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6987/2048) (1323/262144) (by norm_num) hx19
  have hc19r : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-300751483/312500000) := cos_encl2 _ (6987/2048) (isub (-4825548003/5000000000) (-300751483/312500000) (imul_py (-9637633101/10000000000) (-9637510361/10000000000) pt283.1 hd19.1 (by norm_num)) (imul_nx (-2692581/2000000000) (2692581/2000000000) pt283.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1309457427/5000000000) := sin_encl2 _ (6987/2048) (iadd (-27162281/100000000) (-1309457427/5000000000) (imul_py (-166724279/625000000) (-266755449/1000000000) pt283.2 hd19.1 (by norm_num)) (imul_nx (-12159909/2500000000) (12159909/2500000000) pt283.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4825548003/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-300751483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27162281/100000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1309457427/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-476654287/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1879528119/10000000000) := imul_px (-476654287/2500000000) (-1879528119/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-536603001/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-255730457/5000000000) := imul_px (-536603001/10000000000) (-255730457/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-257643211/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-7519491/100000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1553420119/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3634317013/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp120 rp121 h1 h2
  have hx20r : (85650981433155223959/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (342684810504217078817/8192000000000000000) := imul_nn (85650981433155223959/2048000000000000000) (342684810504217078817/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4322591/1048576) (4333281/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8453/2048) (5345/1048576) (by norm_num) hx20
  have hc20r : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5478985973/10000000000) := cos_encl2 _ (8453/2048) (isub (-5564055761/10000000000) (-5478985973/10000000000) (imul_py (-1104311347/2000000000) (-5521484999/10000000000) pt284.1 hd20.1 (by norm_num)) (imul_nx (-21249513/5000000000) (21249513/5000000000) pt284.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16618313/20000000) := sin_encl2 _ (8453/2048) (iadd (-8365555867/10000000000) (-16618313/20000000) (imul_py (-8337410343/10000000000) (-1042162753/1250000000) pt284.2 hd20.1 (by norm_num)) (imul_nx (-7036381/2500000000) (7036381/2500000000) pt284.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5564055761/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5478985973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8365555867/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-16618313/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1068584427/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-260000859/2500000000) := imul_px (-1068584427/10000000000) (-260000859/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1606616307/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-197152159/1250000000) := imul_px (-1606616307/10000000000) (-197152159/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-1178400241/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-223994067/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1500223931/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2057099741/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp122 rp123 h1 h2
  have hx21r : (87045941016923454271/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2176662288585766807/51200000000000000) := imul_nn (87045941016923454271/2048000000000000000) (2176662288585766807/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1259171/262144) (1261917/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (1231/256) (1373/262144) (by norm_num) hx21
  have hc21r : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1012697969/10000000000) := cos_encl2 _ (1231/256) (isub (227104397/2500000000) (1012697969/10000000000) (imul_nn (96055119/1000000000) (960564367/10000000000) pt285.1 hd21.1 (by norm_num)) (imul_nx (-26066801/5000000000) (26066801/5000000000) pt285.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2487147833/2500000000) := sin_encl2 _ (1231/256) (iadd (-4979394963/5000000000) (-2487147833/2500000000) (imul_py (-9953758893/10000000000) (-1990724473/2000000000) pt285.2 hd21.1 (by norm_num)) (imul_px (-5031033/10000000000) (5031033/10000000000) pt285.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (227104397/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1012697969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4979394963/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2487147833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (41957217/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (189333149/10000000000) := imul_nn (41957217/2500000000) (189333149/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2979019/16000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-91899411/500000000) := imul_px (-2979019/16000000) (-91899411/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-1094485807/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1602619387/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-11301967/312500000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (219111521/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (88375994783940651443/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353587437282213734283/8192000000000000000) := imul_nn (88375994783940651443/2048000000000000000) (353587437282213734283/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5718121/1048576) (5729175/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11179/2048) (5527/1048576) (by norm_num) hx22
  have hc22r : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6826558793/10000000000) := cos_encl2 _ (11179/2048) (isub (3374525661/5000000000) (6826558793/10000000000) (imul_nn (678775791/1000000000) (1357570441/2000000000) pt286.1 hd22.1 (by norm_num)) (imul_nx (-9676647/2500000000) (9676647/2500000000) pt286.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1826872027/2500000000) := sin_encl2 _ (11179/2048) (iadd (-461196693/625000000) (-1826872027/2500000000) (imul_py (-1835842151/2500000000) (-229477081/312500000) pt286.2 hd22.1 (by norm_num)) (imul_px (-8944621/2500000000) (8944621/2500000000) pt286.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3374525661/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6826558793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-461196693/625000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1826872027/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1215114901/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (622000873/5000000000) := imul_nn (1215114901/10000000000) (622000873/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-42021867/312500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1315657159/10000000000) := imul_px (-42021867/312500000) (-1315657159/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-973856713/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-358617641/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-26661917/156250000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-548272819/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (79848459/5000000000) (54684337/1250000000) hM hS22 (by norm_num)
  have e2 := imul_px (-23827213653/10000000000) (-3061653939/2000000000) hT hI22 (by norm_num)
  have e3 := icmul (13366263911/5000000000) (6842009603/2500000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (3065011087/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (12497243413/10000000000) := iadd (3065011087/10000000000) (12497243413/10000000000) (iadd (-4733503347/2000000000) (-14870794999/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13598686921/10000000000) (-2503231683/5000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (488305479/10000000000) (383265057/5000000000) hM hI22 (by norm_num)
  have f3 := icmul (-462240537/156250000) (-14472228749/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (14579240463/10000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (24088625523/10000000000) := isub (14579240463/10000000000) (24088625523/10000000000) (isub (-2873043407/2000000000) (-1098953769/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-55882891/1000000000) (-270552927/5000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-3755408897/2000000000) (-18367164957/10000000000) hT hi22 (by norm_num)
  have hY := iadd (-3867174679/2000000000) (-18908270811/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1696354987/1000000000) (17370923307/10000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (292939289/5000000000) (604064339/10000000000) hM hi22 (by norm_num)
  have hYI := isub (16359485531/10000000000) (16785044729/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-122022096077/625000000) (-390278824329/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (14178581237/10000000000) (7636423111/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-242873120913/10000000000) (-237116807493/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-2053739241/10000000000) (-186541519/1000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-122463430077/5000000000) (-238982222683/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1722860533/10000000000) (1899944737/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (256736564617/10000000000) (65633232543/2500000000) hw hi22 (by norm_num)
  have hZI := isub (-260810069639/10000000000) (-6370915497/250000000) g3 g4 (by norm_num)
  have hPR2 : (11591393233/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (1062997221/500000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5198801167/10000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (3735898133/2500000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11591393233/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5198801167/10000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (141/256) (71/128) (114391/8192) (3057307/16777216) (11591393233/10000000000) (5198801167/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (114391/8192) ≤ t) (h4 : t ≤ (57209/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114391/8192) ≤ t ∧ t ≤ (57209/4096) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp84 rp85 h1 h2
  have hx2r : (39644899565663085237/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19827128526352376153/2048000000000000000) := imul_nn (39644899565663085237/4096000000000000000) (19827128526352376153/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (445087/131072) (445409/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6957/2048) (161/131072) (by norm_num) hx2
  have hc2r : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9672563489/10000000000) := cos_encl2 _ (6957/2048) (isub (-1209847081/1250000000) (-9672563489/10000000000) (imul_py (-9675673719/10000000000) (-4837833209/5000000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-3102929/10000000000) (3102929/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2514244199/10000000000) := sin_encl2 _ (6957/2048) (iadd (-634503999/2500000000) (-2514244199/10000000000) (imul_py (-2526131051/10000000000) (-315766143/1250000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-2376989/2000000000) (2376989/2000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1209847081/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9672563489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-634503999/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2514244199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3303610891/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-658512351/1000000000) := imul_px (-3303610891/5000000000) (-658512351/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-866288953/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-855854221/5000000000) := imul_px (-866288953/5000000000) (-855854221/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1696389109/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (341487649/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-866288953/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-855854221/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp86 rp87 h1 h2
  have hx3r : (62835679156463579299/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62850510422464763791/4096000000000000000) := imul_nn (62835679156463579299/4096000000000000000) (62850510422464763791/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2909137/1048576) (2913327/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2843/1024) (2095/1048576) (by norm_num) hx3
  have hc3r : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9333278063/10000000000) := cos_encl2 _ (2843/1024) (isub (-9347568443/10000000000) (-9333278063/10000000000) (imul_py (-373617303/400000000) (-9340413931/10000000000) pt287.1 hd3.1 (by norm_num)) (imul_px (-1783967/2500000000) (1783967/2500000000) pt287.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3590260683/10000000000) := sin_encl2 _ (2843/1024) (iadd (3552930161/10000000000) (3590260683/10000000000) (imul_nn (3571591857/10000000000) (3571598987/10000000000) pt287.2 hd3.1 (by norm_num)) (imul_nx (-291589/156250000) (291589/156250000) pt287.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9347568443/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9333278063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3552930161/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3590260683/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2551992063/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-634294459/1250000000) := imul_px (-2551992063/5000000000) (-634294459/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1931671937/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (980181833/5000000000) := imul_nn (1931671937/10000000000) (980181833/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-427801477/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-829739591/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (199094031/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (31081903/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp88 rp89 h1 h2
  have hx4r : (79289799131379362289/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3965425705267935151/204800000000000000) := imul_nn (79289799131379362289/4096000000000000000) (3965425705267935151/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (266497/524288) (269055/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (523/1024) (1279/524288) (by norm_num) hx4
  have hc4r : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218393609/250000000) := cos_encl2 _ (523/1024) (isub (4355934323/5000000000) (218393609/250000000) (imul_nn (8723793523/10000000000) (8723819483/10000000000) pt288.1 hd4.1 (by norm_num)) (imul_px (-11924877/10000000000) (11924877/10000000000) pt288.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2454765137/5000000000) := sin_encl2 _ (523/1024) (iadd (4866952229/10000000000) (2454765137/5000000000) (imul_nn (2444116989/5000000000) (195529941/400000000) pt288.2 hd4.1 (by norm_num)) (imul_px (-21281749/10000000000) (21281749/10000000000) pt288.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4355934323/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (218393609/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4866952229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2454765137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2018952291/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2035479293/5000000000) := imul_nn (2018952291/5000000000) (2035479293/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2255806361/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (71496821/312500000) := imul_nn (2255806361/10000000000) (71496821/312500000) hp4 hs4 (by norm_num)
  have hS4 : (1163349337/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (602869851/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (306862549/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (317069187/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp90 rp91 h1 h2
  have hx5r : (184105212241142406297/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9207433353249334291/409600000000000000) := imul_nn (184105212241142406297/8192000000000000000) (9207433353249334291/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3800273/1048576) (3805999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1857/512) (2863/1048576) (by norm_num) hx5
  have hc5r : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-220807437/250000000) := cos_encl2 _ (1857/512) (isub (-8857806287/10000000000) (-220807437/250000000) (imul_py (-8845068369/10000000000) (-4422517699/5000000000) pt289.1 hd5.1 (by norm_num)) (imul_nx (-6368959/5000000000) (6368959/5000000000) pt289.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-928220919/2000000000) := sin_encl2 _ (1857/512) (iadd (-2344711299/5000000000) (-928220919/2000000000) (imul_py (-1166318073/2500000000) (-4665254901/10000000000) pt289.2 hd5.1 (by norm_num)) (imul_nx (-12075153/5000000000) (12075153/5000000000) pt289.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8857806287/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-220807437/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2344711299/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-928220919/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3650453121/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3617125917/10000000000) := imul_px (-3650453121/10000000000) (-3617125917/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1932591073/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-237586253/1250000000) := imul_px (-1932591073/10000000000) (-237586253/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1323754447/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1205646513/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (522309319/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (39741467/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp92 rp93 h1 h2
  have hx6r : (204961157444359598311/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20500953495023742901/819200000000000000) := imul_nn (204961157444359598311/8192000000000000000) (20500953495023742901/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6469375/1048576) (6476033/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6321/1024) (3329/1048576) (by norm_num) hx6
  have hc6r : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (49713449/50000000) := cos_encl2 _ (6321/1024) (isub (9935648203/10000000000) (49713449/50000000) (imul_nn (2484785989/2500000000) (9939194047/10000000000) pt290.1 hd6.1 (by norm_num)) (imul_nx (-3495753/10000000000) (3495753/10000000000) pt290.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1069539899/10000000000) := sin_encl2 _ (6321/1024) (iadd (-283163749/2500000000) (-1069539899/10000000000) (imul_py (-1101100223/10000000000) (-68818417/625000000) pt290.2 hd6.1 (by norm_num)) (imul_px (-31554773/10000000000) (31554773/10000000000) pt290.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9935648203/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (49713449/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-283163749/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1069539899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (73552129/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3706063981/10000000000) := imul_nn (73552129/200000000) (3706063981/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-422188761/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-24742641/625000000) := imul_px (-422188761/10000000000) (-24742641/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2353852003/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (625104367/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (50060279/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (7499413/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp94 rp95 h1 h2
  have hx7r : (222594607860479468189/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27830893429339093659/1024000000000000000) := imul_nn (222594607860479468189/8192000000000000000) (27830893429339093659/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (534535/262144) (536313/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4183/2048) (889/262144) (by norm_num) hx7
  have hc7r : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4513636027/10000000000) := cos_encl2 _ (4183/2048) (isub (-4574081243/10000000000) (-4513636027/10000000000) (imul_py (-45438717/100000000) (-454384557/1000000000) pt291.1 hd7.1 (by norm_num)) (imul_px (-30209543/10000000000) (30209543/10000000000) pt291.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115431559/1250000000) := sin_encl2 _ (4183/2048) (iadd (889258229/1000000000) (1115431559/1250000000) (imul_nn (1113498971/1250000000) (4454021497/5000000000) pt291.2 hd7.1 (by norm_num)) (imul_nx (-7704739/5000000000) (7704739/5000000000) pt291.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4574081243/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4513636027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (889258229/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1115431559/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1566173663/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1533772801/10000000000) := imul_px (-1566173663/10000000000) (-1533772801/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3021776849/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (763851553/2500000000) := imul_nn (3021776849/10000000000) (763851553/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (39383917/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (966644667/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3121897407/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (823846857/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (237869397394191164291/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118962771158012710943/4096000000000000000) := imul_nn (237869397394191164291/8192000000000000000) (118962771158012710943/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2046845/524288) (2050691/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8003/2048) (1923/524288) (by norm_num) hx8
  have hc8r : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7180568213/10000000000) := cos_encl2 _ (8003/2048) (isub (-3615739109/5000000000) (-7180568213/10000000000) (imul_py (-1801511863/2500000000) (-7205998979/10000000000) pt292.1 hd8.1 (by norm_num)) (imul_nx (-12715383/5000000000) (12715383/5000000000) pt292.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6906983699/10000000000) := sin_encl2 _ (8003/2048) (iadd (-3479945737/5000000000) (-6906983699/10000000000) (imul_py (-3466730453/5000000000) (-6933414267/10000000000) pt292.2 hd8.1 (by norm_num)) (imul_nx (-3303821/1250000000) (3303821/1250000000) pt292.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3615739109/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7180568213/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3479945737/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6906983699/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-460100057/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2265822517/10000000000) := imul_px (-460100057/2000000000) (-2265822517/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2214102267/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-272436643/1250000000) := imul_px (-2214102267/10000000000) (-272436643/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-302564389/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-25983557/200000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (45389757/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (278973571/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp98 rp99 h1 h2
  have hx9r : (62835679156490118011/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125701020844878783199/4096000000000000000) := imul_nn (62835679156490118011/2048000000000000000) (125701020844878783199/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2909013/524288) (2912939/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11371/2048) (1963/524288) (by norm_num) hx9
  have hc9r : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3735236019/5000000000) := cos_encl2 _ (11371/2048) (isub (7420430591/10000000000) (3735236019/5000000000) (imul_nn (372271261/500000000) (7445477409/10000000000) pt293.1 hd9.1 (by norm_num)) (imul_nx (-24994629/10000000000) (24994629/10000000000) pt293.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-415485537/625000000) := sin_encl2 _ (11371/2048) (iadd (-6703568987/10000000000) (-415485537/625000000) (imul_py (-3337846093/5000000000) (-6675645393/10000000000) pt293.2 hd9.1 (by norm_num)) (imul_px (-27876801/10000000000) (27876801/10000000000) pt293.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7420430591/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3735236019/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6703568987/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-415485537/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2193423531/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2227252243/10000000000) := imul_nn (2193423531/10000000000) (2227252243/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1998607181/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-39300609/200000000) := imul_px (-1998607181/10000000000) (-39300609/200000000) hp9 hs9 (by norm_num)
  have hS9 : (340300793/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (928074393/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1090812041/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-424568083/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (26339501137257484601/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65864295292573704021/2048000000000000000) := imul_nn (26339501137257484601/819200000000000000) (65864295292573704021/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (772571/1048576) (780837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1517/2048) (4133/1048576) (by norm_num) hx10
  have hc10r : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851602301/2500000000) := cos_encl2 _ (1517/2048) (isub (7353155221/10000000000) (1851602301/2500000000) (imul_nn (7379753549/10000000000) (1844952719/2500000000) pt294.1 hd10.1 (by norm_num)) (imul_px (-3324791/1250000000) (3324791/1250000000) pt294.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355460347/2000000000) := sin_encl2 _ (1517/2048) (iadd (3359536867/5000000000) (1355460347/2000000000) (imul_nn (1687040381/2500000000) (1349642789/2000000000) pt294.2 hd10.1 (by norm_num)) (imul_px (-2908779/1000000000) (2908779/1000000000) pt294.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7353155221/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1851602301/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3359536867/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1355460347/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2050151793/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (41673183/200000000) := imul_nn (2050151793/10000000000) (41673183/200000000) hp10 hc10 (by norm_num)
  have hi10 : (1873361931/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1906671153/10000000000) := imul_nn (1873361931/10000000000) (1906671153/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2730753379/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3011733543/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (78254989/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1057534987/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp102 rp103 h1 h2
  have hx11r : (137148819075285636347/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137181190661573036967/4096000000000000000) := imul_nn (137148819075285636347/4096000000000000000) (137181190661573036967/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2168107/1048576) (2176725/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4243/2048) (4309/1048576) (by norm_num) hx11
  have hc11r : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1191694469/2500000000) := cos_encl2 _ (4243/2048) (isub (-4838906193/10000000000) (-1191694469/2500000000) (imul_py (-600357789/1250000000) (-4802821757/10000000000) pt295.1 hd11.1 (by norm_num)) (imul_px (-36043881/10000000000) (36043881/10000000000) pt295.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (175817099/200000000) := sin_encl2 _ (4243/2048) (iadd (8751307291/10000000000) (175817099/200000000) (imul_nn (877104409/1000000000) (8771118151/10000000000) pt295.2 hd11.1 (by norm_num)) (imul_nx (-19736799/10000000000) (19736799/10000000000) pt295.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-4838906193/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1191694469/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8751307291/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (175817099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-10333747/80000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1260599477/10000000000) := imul_px (-10333747/80000000) (-1260599477/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1157164617/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2346668527/10000000000) := imul_nn (1157164617/5000000000) (2346668527/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (359758751/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (875567033/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (774219781/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1702101757/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp104 rp105 h1 h2
  have hx12r : (284250956575791923633/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142159024527772779637/4096000000000000000) := imul_nn (284250956575791923633/8192000000000000000) (142159024527772779637/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3441813/1048576) (3450731/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6731/2048) (4459/1048576) (by norm_num) hx12
  have hc12r : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888782851/10000000000) := cos_encl2 _ (6731/2048) (isub (-9901163603/10000000000) (-9888782851/10000000000) (imul_py (-9895017961/10000000000) (-9894928493/10000000000) pt296.1 hd12.1 (by norm_num)) (imul_nx (-3072821/5000000000) (3072821/5000000000) pt296.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1403114737/10000000000) := sin_encl2 _ (6731/2048) (iadd (-1487283623/10000000000) (-1403114737/10000000000) (imul_py (-722602857/5000000000) (-722596323/5000000000) pt296.2 hd12.1 (by norm_num)) (imul_nx (-42077909/10000000000) (42077909/10000000000) pt296.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9901163603/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9888782851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1487283623/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1403114737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1259690113/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-498384113/2000000000) := imul_px (-1259690113/5000000000) (-498384113/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-378443697/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-176788717/5000000000) := imul_px (-378443697/10000000000) (-176788717/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-540172611/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-740786499/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2718435427/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (19066413/62500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (293407121949275380209/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14673818779106815787/409600000000000000) := imul_nn (293407121949275380209/8192000000000000000) (14673818779106815787/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4614121/1048576) (4623383/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9021/2048) (4631/1048576) (by norm_num) hx13
  have hc13r : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2985636863/10000000000) := cos_encl2 _ (9021/2048) (isub (-3069849691/10000000000) (-2985636863/10000000000) (imul_py (-1513879021/5000000000) (-23654129/78125000) pt297.1 hd13.1 (by norm_num)) (imul_nx (-42091649/10000000000) (42091649/10000000000) pt297.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4758576577/5000000000) := sin_encl2 _ (9021/2048) (iadd (-2385997521/2500000000) (-4758576577/5000000000) (imul_py (-4765309047/5000000000) (-1191315643/1250000000) pt297.2 hd13.1 (by norm_num)) (imul_nx (-1337199/1000000000) (1337199/1000000000) pt297.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3069849691/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2985636863/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2385997521/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4758576577/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-747443243/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-719691339/10000000000) := imul_px (-747443243/10000000000) (-719691339/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-464751803/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-57353029/250000000) := imul_px (-464751803/2000000000) (-57353029/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-365557693/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-730238919/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (98669103/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (18912623/250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp108 rp109 h1 h2
  have hx14r : (3773555087398895989/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18872228846251304971/512000000000000000) := imul_nn (3773555087398895989/102400000000000000) (18872228846251304971/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5699015/1048576) (5708345/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2785/512) (4665/1048576) (by norm_num) hx14
  have hc14r : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3340014677/5000000000) := cos_encl2 _ (2785/512) (isub (3306742833/5000000000) (3340014677/5000000000) (imul_nn (332336231/500000000) (1038561/1562500) pt298.1 hd14.1 (by norm_num)) (imul_nx (-16619477/5000000000) (16619477/5000000000) pt298.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3720822713/5000000000) := sin_encl2 _ (2785/512) (iadd (-3750430527/5000000000) (-3720822713/5000000000) (imul_py (-747129021/1000000000) (-747121627/1000000000) pt298.2 hd14.1 (by norm_num)) (imul_px (-7392711/2500000000) (7392711/2500000000) pt298.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3306742833/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3340014677/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3750430527/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3720822713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (305997079/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (390348763/2500000000) := imul_nn (305997079/2000000000) (390348763/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-876628433/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-860787291/5000000000) := imul_px (-876628433/5000000000) (-860787291/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-29780307/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (50458607/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-679290227/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-482534831/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp110 rp111 h1 h2
  have hx15r : (309776570554175490961/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605175171698857331/16000000000000000) := imul_nn (309776570554175490961/8192000000000000000) (605175171698857331/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (30253/262144) (32723/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (123/1024) (1235/262144) (by norm_num) hx15
  have hc15r : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2483397827/2500000000) := cos_encl2 _ (123/1024) (isub (9922190521/10000000000) (2483397827/2500000000) (imul_nn (4963917913/5000000000) (9927946003/10000000000) pt299.1 hd15.1 (by norm_num)) (imul_px (-1129061/2000000000) (1129061/2000000000) pt299.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245057567/10000000000) := sin_encl2 _ (123/1024) (iadd (1799219/15625000) (1245057567/10000000000) (imul_nn (599136107/5000000000) (1198285513/10000000000) pt299.2 hd15.1 (by norm_num)) (imul_px (-23386027/5000000000) (23386027/5000000000) pt299.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9922190521/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2483397827/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1799219/15625000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1245057567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (552311651/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (447061747/2000000000) := imul_nn (552311651/2500000000) (447061747/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (256389737/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (140084687/5000000000) := imul_nn (256389737/10000000000) (140084687/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (955721767/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2336225949/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1102190717/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-10701567/156250000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp112 rp113 h1 h2
  have hx16r : (158579598262811687611/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39654257052666708321/1024000000000000000) := imul_nn (158579598262811687611/4096000000000000000) (39654257052666708321/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (8325/8192) (8403/8192) hx16r (by norm_num)
  have hd16 := dtrig _ (2091/2048) (39/8192) (by norm_num) hx16
  have hc16r : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1316440147/2500000000) := cos_encl2 _ (2091/2048) (isub (5184518443/10000000000) (1316440147/2500000000) (imul_nn (1306277477/2500000000) (5225169123/10000000000) pt300.1 hd16.1 (by norm_num)) (imul_px (-8118293/2000000000) (8118293/2000000000) pt300.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8551164891/10000000000) := sin_encl2 _ (2091/2048) (iadd (8501316899/10000000000) (8551164891/10000000000) (imul_nn (8526192583/10000000000) (8526289207/10000000000) pt300.2 hd16.1 (by norm_num)) (imul_px (-6218921/2500000000) (6218921/2500000000) pt300.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5184518443/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1316440147/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8501316899/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8551164891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (222755157/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1143548907/10000000000) := imul_nn (222755157/2000000000) (1143548907/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1826314441/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1857029977/10000000000) := imul_nn (1826314441/10000000000) (1857029977/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3025219319/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (434971857/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (181030931/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1172129689/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp114 rp115 h1 h2
  have hx17r : (81023526909956769229/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162085302200163263199/4096000000000000000) := imul_nn (81023526909956769229/2048000000000000000) (162085302200163263199/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (976669/524288) (981731/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3825/2048) (2531/524288) (by norm_num) hx17
  have hc17r : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-287917877/1000000000) := cos_encl2 _ (3825/2048) (isub (-118861567/400000000) (-287917877/1000000000) (imul_py (-2925376017/10000000000) (-365667741/1250000000) pt301.1 hd17.1 (by norm_num)) (imul_px (-23081579/5000000000) (23081579/5000000000) pt301.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197082807/1250000000) := sin_encl2 _ (3825/2048) (iadd (4774153263/5000000000) (1197082807/1250000000) (imul_nn (9562428777/10000000000) (1912508041/2000000000) pt301.2 hd17.1 (by norm_num)) (imul_nx (-14122251/10000000000) (14122251/10000000000) pt301.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-118861567/400000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-287917877/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4774153263/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1197082807/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-3900799/62500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-149518057/2500000000) := imul_px (-3900799/62500000) (-149518057/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (1983404789/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1005718131/5000000000) := imul_nn (1983404789/10000000000) (1005718131/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2401091479/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (720425657/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2707528513/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3183565951/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp116 rp117 h1 h2
  have hx18r : (41329064469674071073/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8267763894876645277/204800000000000000) := imul_nn (41329064469674071073/1024000000000000000) (8267763894876645277/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (43601/16384) (43759/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (1365/512) (79/16384) (by norm_num) hx18
  have hc18r : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8868106833/10000000000) := cos_encl2 _ (1365/512) (isub (-557022709/625000000) (-8868106833/10000000000) (imul_py (-8890286763/10000000000) (-4445091707/5000000000) pt302.1 hd18.1 (by norm_num)) (imul_px (-22076581/10000000000) (22076581/10000000000) pt302.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (577672771/1250000000) := sin_encl2 _ (1365/512) (iadd (2267797487/5000000000) (577672771/1250000000) (imul_nn (2289230979/5000000000) (286157199/625000000) pt302.2 hd18.1 (by norm_num)) (imul_nx (-5358373/1250000000) (5358373/1250000000) pt302.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-557022709/625000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8868106833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (2267797487/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (577672771/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-181389731/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1784623661/10000000000) := imul_px (-181389731/1000000000) (-1784623661/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (22818653/250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (188114249/2000000000) := imul_nn (22818653/250000000) (188114249/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (587194169/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1097078967/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3620274633/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1031034299/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp118 rp119 h1 h2
  have hx19r : (336817319265720596109/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21056051194898015653/512000000000000000) := imul_nn (336817319265720596109/8192000000000000000) (21056051194898015653/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1790863/524288) (1796209/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3503/1024) (2673/524288) (by norm_num) hx19
  have hc19r : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4799145051/5000000000) := cos_encl2 _ (3503/1024) (isub (-4813263057/5000000000) (-4799145051/5000000000) (imul_py (-9612470573/10000000000) (-9612345643/10000000000) pt303.1 hd19.1 (by norm_num)) (imul_nx (-14055541/10000000000) (14055541/10000000000) pt303.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-676960129/2500000000) := sin_encl2 _ (3503/1024) (iadd (-2805891691/10000000000) (-676960129/2500000000) (imul_py (-2756884019/10000000000) (-689212047/2500000000) pt303.2 hd19.1 (by norm_num)) (imul_nx (-6125959/1250000000) (6125959/1250000000) pt303.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4813263057/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4799145051/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2805891691/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-676960129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-237720407/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1874497837/10000000000) := imul_px (-237720407/1250000000) (-1874497837/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-138579111/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-528827649/10000000000) := imul_px (-138579111/2500000000) (-528827649/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1314569087/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-77741887/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3065958189/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3595309547/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp120 rp121 h1 h2
  have hx20r : (342684810504006828159/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171382847637801530383/4096000000000000000) := imul_nn (342684810504006828159/8192000000000000000) (171382847637801530383/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4333267/1048576) (4344109/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4237/1024) (5421/1048576) (by norm_num) hx20
  have hc20r : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337019409/625000000) := cos_encl2 _ (4237/1024) (isub (-2739585343/5000000000) (-337019409/625000000) (imul_py (-5435776937/10000000000) (-5435704293/10000000000) pt304.1 hd20.1 (by norm_num)) (imul_nx (-43393749/10000000000) (43393749/10000000000) pt304.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8365374149/10000000000) := sin_encl2 _ (4237/1024) (iadd (-1052711353/1250000000) (-8365374149/10000000000) (imul_py (-2098397143/2500000000) (-8393476401/10000000000) pt304.2 hd20.1 (by norm_num)) (imul_nx (-7025563/2500000000) (7025563/2500000000) pt304.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2739585343/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-337019409/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1052711353/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8365374149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1052282133/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-511775493/5000000000) := imul_px (-1052282133/10000000000) (-511775493/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-808698551/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-63515533/400000000) := imul_px (-808698551/5000000000) (-63515533/400000000) hp20 hs20 (by norm_num)
  have hS20 : (-118342561/500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-14070077/78125000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1448561087/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1003710611/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp122 rp123 h1 h2
  have hx21r : (348265966173512324071/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1088588025873566393/25600000000000000) := imul_nn (348265966173512324071/8192000000000000000) (1088588025873566393/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5047655/1048576) (5058201/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9869/2048) (5273/1048576) (by norm_num) hx21
  have hc21r : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (139072443/1250000000) := cos_encl2 _ (9869/2048) (isub (1012561003/10000000000) (139072443/1250000000) (imul_nn (212512711/2000000000) (33205531/312500000) pt305.1 hd21.1 (by norm_num)) (imul_nx (-6250319/1250000000) (6250319/1250000000) pt305.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968958559/5000000000) := sin_encl2 _ (9869/2048) (iadd (-497436483/500000000) (-4968958559/5000000000) (imul_py (-2485846563/2500000000) (-4971630263/5000000000) pt305.2 hd21.1 (by norm_num)) (imul_px (-333963/625000000) (333963/625000000) pt305.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1012561003/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (139072443/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-497436483/500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4968958559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (187069217/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (52001731/2500000000) := imul_nn (187069217/10000000000) (52001731/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-14531297/78125000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-73440647/400000000) := imul_px (-14531297/78125000) (-73440647/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-2179782003/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-398240733/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-411444929/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (171405047/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (353587437282003254843/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176835447714227216517/4096000000000000000) := imul_nn (353587437282003254843/8192000000000000000) (176835447714227216517/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5728803/1048576) (5739997/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (175/32) (5597/1048576) (by norm_num) hx22
  have hc22r : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6901615497/10000000000) := cos_encl2 _ (175/32) (isub (6823871249/10000000000) (6901615497/10000000000) (imul_nn (686269449/1000000000) (107231129/156250000) pt306.1 hd22.1 (by norm_num)) (imul_nx (-38823241/10000000000) (38823241/10000000000) pt306.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7236646531/10000000000) := sin_encl2 _ (175/32) (iadd (-228437919/312500000) (-7236646531/10000000000) (imul_py (-7273381777/10000000000) (-3636639081/5000000000) pt306.2 hd22.1 (by norm_num)) (imul_px (-36631631/10000000000) (36631631/10000000000) pt306.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (6823871249/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6901615497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-228437919/312500000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-7236646531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (245717131/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (628839653/5000000000) := imul_nn (245717131/2000000000) (628839653/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-666050767/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1302902677/10000000000) := imul_px (-666050767/5000000000) (-1302902677/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-237799087/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-167641813/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1743546463/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-113149763/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (149305989/10000000000) (85459047/2000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-12176092481/5000000000) (-7899972253/5000000000) hT hI22 (by norm_num)
  have e3 := icmul (2702888441/1000000000) (6917236183/2500000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (2826005437/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (12296295461/10000000000) := iadd (2826005437/10000000000) (12296295461/10000000000) (iadd (-24202878973/10000000000) (-15372649271/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13285398407/10000000000) (-936363019/2000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (251935019/5000000000) (783233763/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-7326558437/2500000000) (-14331929447/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (3648806681/2500000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (4824109723/2000000000) := isub (3648806681/2500000000) (4824109723/2000000000) (isub (-1406863217/1000000000) (-5185685133/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-282486563/5000000000) (-547104549/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-18605516763/10000000000) (-9096700447/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-19170489889/10000000000) (-18740505443/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (17155656941/10000000000) (4391514613/2500000000) hT hr22 (by norm_num)
  have v2 := imul_nx (9065607/156250000) (299202493/5000000000) hM hi22 (by norm_num)
  have hYI := isub (3311450391/2000000000) (4246464901/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244159263447/1250000000) (-195231447473/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7090964317/5000000000) (15276451111/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-49131848481/2000000000) (-23985855577/1000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-508744599/2500000000) (-923883639/5000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-247694220801/10000000000) (-30213290381/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1742371407/10000000000) (480321911/2500000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (254367575547/10000000000) (260195943503/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-504792133/19531250) (-252446287903/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11258022473/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (20965986153/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2561653059/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (14885686699/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11258022473/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2561653059/5000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (141/256) (71/128) (57209/4096) (3057307/16777216) (11258022473/10000000000) (2561653059/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

end RB2_H_c62
end EM

#print axioms EM.RB2_H_c62.tile0
#print axioms EM.RB2_H_c62.tile1
#print axioms EM.RB2_H_c62.tile2
#print axioms EM.RB2_H_c62.tile3
#print axioms EM.RB2_H_c62.tile4
#print axioms EM.RB2_H_c62.tile5
#print axioms EM.RB2_H_c62.tile6
#print axioms EM.RB2_H_c62.tile7
#print axioms EM.RB2_H_c62.tile8
#print axioms EM.RB2_H_c62.tile9
