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
namespace RB2_H_c64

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

theorem pt0 : ((-4832239583/5000000000) ≤ Real.cos (3483/1024) ∧ Real.cos (3483/1024) ≤ (-1932895833/2000000000)) ∧ ((-642156643/2500000000) ≤ Real.sin (3483/1024) ∧ Real.sin (3483/1024) ≤ (-2568626571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 144 256 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (5695561/8388608) :=
  rpow_hi 2 (by norm_num) (143/256) 143 256 (5695561/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4682314687/5000000000) ≤ Real.cos (1425/512) ∧ Real.cos (1425/512) ≤ (-9364629373/10000000000)) ∧ ((175383271/500000000) ≤ Real.sin (1425/512) ∧ Real.sin (1425/512) ≤ (3507665421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 144 256 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (9082451/16777216) :=
  rpow_hi 3 (by norm_num) (143/256) 143 256 (9082451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((271266249/312500000) ≤ Real.cos (133/256) ∧ Real.cos (133/256) ≤ (8680519969/10000000000)) ∧ ((496473293/1000000000) ≤ Real.sin (133/256) ∧ Real.sin (133/256) ≤ (4964732931/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 144 256 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (7734159/16777216) :=
  rpow_hi 4 (by norm_num) (143/256) 143 256 (7734159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2198610943/2500000000) ≤ Real.cos (3725/1024) ∧ Real.cos (3725/1024) ≤ (-8794443771/10000000000)) ∧ ((-4760016677/10000000000) ≤ Real.sin (3725/1024) ∧ Real.sin (3725/1024) ≤ (-1190004169/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 144 256 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (853473/2097152) :=
  rpow_hi 5 (by norm_num) (143/256) 143 256 (853473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9951894359/10000000000) ≤ Real.cos (12667/2048) ∧ Real.cos (12667/2048) ≤ (248797359/250000000)) ∧ ((-979693147/10000000000) ≤ Real.sin (12667/2048) ∧ Real.sin (12667/2048) ≤ (-489846573/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 144 256 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (6166655/16777216) :=
  rpow_hi 6 (by norm_num) (143/256) 143 256 (6166655/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-932182689/2000000000) ≤ Real.cos (2105/1024) ∧ Real.cos (2105/1024) ≤ (-1165228361/2500000000)) ∧ ((221184151/250000000) ≤ Real.sin (2105/1024) ∧ Real.sin (2105/1024) ≤ (8847366041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 144 256 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2828939/8388608) :=
  rpow_hi 7 (by norm_num) (143/256) 143 256 (2828939/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7110583527/10000000000) ≤ Real.cos (8031/2048) ∧ Real.cos (8031/2048) ≤ (-3555291763/5000000000)) ∧ ((-281253201/400000000) ≤ Real.sin (8031/2048) ∧ Real.sin (8031/2048) ≤ (-878916253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 144 256 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2625607/8388608) :=
  rpow_hi 8 (by norm_num) (143/256) 143 256 (2625607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1885615893/2500000000) ≤ Real.cos (11401/2048) ∧ Real.cos (11401/2048) ≤ (7542463573/10000000000)) ∧ ((-1313183053/2000000000) ≤ Real.sin (11401/2048) ∧ Real.sin (11401/2048) ≤ (-51296213/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 144 256 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2458421/8388608) :=
  rpow_hi 9 (by norm_num) (143/256) 143 256 (2458421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((7276823543/10000000000) ≤ Real.cos (387/512) ∧ Real.cos (387/512) ≤ (909602943/1250000000)) ∧ ((3429571369/5000000000) ≤ Real.sin (387/512) ∧ Real.sin (387/512) ≤ (6859142739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 144 256 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2317909/8388608) :=
  rpow_hi 10 (by norm_num) (143/256) 143 256 (2317909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 144 256 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (549433/2097152) :=
  rpow_hi 11 (by norm_num) (143/256) 143 256 (549433/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-986966283/1000000000) ≤ Real.cos (6765/2048) ∧ Real.cos (6765/2048) ≤ (-9869662829/10000000000)) ∧ ((-804635887/5000000000) ≤ Real.sin (6765/2048) ∧ Real.sin (6765/2048) ≤ (-1609271773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 144 256 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4186935/16777216) :=
  rpow_hi 12 (by norm_num) (143/256) 143 256 (4186935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-717281231/2500000000) ≤ Real.cos (9055/2048) ∧ Real.cos (9055/2048) ≤ (-2869124923/10000000000)) ∧ ((-4789783977/5000000000) ≤ Real.sin (9055/2048) ∧ Real.sin (9055/2048) ≤ (-9579567953/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 144 256 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4003855/16777216) :=
  rpow_hi 13 (by norm_num) (143/256) 143 256 (4003855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3388544019/5000000000) ≤ Real.cos (1397/256) ∧ Real.cos (1397/256) ≤ (6777088039/10000000000)) ∧ ((-1470660773/2000000000) ≤ Real.sin (1397/256) ∧ Real.sin (1397/256) ≤ (-919162983/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 144 256 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3841495/16777216) :=
  rpow_hi 14 (by norm_num) (143/256) 143 256 (3841495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9905349693/10000000000) ≤ Real.cos (141/1024) ∧ Real.cos (141/1024) ≤ (4952674847/5000000000)) ∧ ((343151519/2500000000) ≤ Real.sin (141/1024) ∧ Real.sin (141/1024) ≤ (1372606077/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 144 256 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (462033/2097152) :=
  rpow_hi 15 (by norm_num) (143/256) 143 256 (462033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2533038071/5000000000) ≤ Real.cos (2129/2048) ∧ Real.cos (2129/2048) ≤ (5066076143/10000000000)) ∧ ((4310883683/5000000000) ≤ Real.sin (2129/2048) ∧ Real.sin (2129/2048) ≤ (8621767367/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 144 256 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (445673/2097152) :=
  rpow_hi 16 (by norm_num) (143/256) 143 256 (445673/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-606823/1953125) ≤ Real.cos (483/256) ∧ Real.cos (483/256) ≤ (-3106933759/10000000000)) ∧ ((380204077/400000000) ≤ Real.sin (483/256) ∧ Real.sin (483/256) ≤ (4752550963/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 144 256 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3446665/16777216) :=
  rpow_hi 17 (by norm_num) (143/256) 143 256 (3446665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-89758581/100000000) ≤ Real.cos (5499/2048) ∧ Real.cos (5499/2048) ≤ (-8975858099/10000000000)) ∧ ((4408397823/10000000000) ≤ Real.sin (5499/2048) ∧ Real.sin (5499/2048) ≤ (4305076/9765625)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 144 256 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1669179/8388608) :=
  rpow_hi 18 (by norm_num) (143/256) 143 256 (1669179/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-955679523/1000000000) ≤ Real.cos (3523/1024) ∧ Real.cos (3523/1024) ≤ (-9556795229/10000000000)) ∧ ((-368011229/1250000000) ≤ Real.sin (3523/1024) ∧ Real.sin (3523/1024) ≤ (-2944089831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 144 256 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3239041/16777216) :=
  rpow_hi 19 (by norm_num) (143/256) 143 256 (3239041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-5270813323/10000000000) ≤ Real.cos (4257/1024) ∧ Real.cos (4257/1024) ≤ (-2635406661/5000000000)) ∧ ((-8498148441/10000000000) ≤ Real.sin (4257/1024) ∧ Real.sin (4257/1024) ≤ (-212453711/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 144 256 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3147553/16777216) :=
  rpow_hi 20 (by norm_num) (143/256) 143 256 (3147553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((630706351/5000000000) ≤ Real.cos (4955/1024) ∧ Real.cos (4955/1024) ≤ (1261412703/10000000000)) ∧ ((-4960061441/5000000000) ≤ Real.sin (4955/1024) ∧ Real.sin (4955/1024) ≤ (-9920122881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (9/16) 144 256 (3026713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (191433/1048576) :=
  rpow_hi 21 (by norm_num) (143/256) 143 256 (191433/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1751754257/2500000000) ≤ Real.cos (11241/2048) ∧ Real.cos (11241/2048) ≤ (7007017029/10000000000)) ∧ ((-17836359/25000000) ≤ Real.sin (11241/2048) ∧ Real.sin (11241/2048) ≤ (-7134543599/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 22 (by norm_num) (9/16) 144 256 (1474269/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2984361/16777216) :=
  rpow_hi 22 (by norm_num) (143/256) 143 256 (2984361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (137/256) 137 256 (11577685/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 136 256 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9378259711/10000000000) ≤ Real.cos (1427/512) ∧ Real.cos (1427/512) ≤ (-937825971/1000000000)) ∧ ((433882271/1250000000) ≤ Real.sin (1427/512) ∧ Real.sin (1427/512) ≤ (3471058169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (137/256) 137 256 (582459/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 136 256 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (137/256) 137 256 (7989573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 136 256 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (137/256) 137 256 (3545125/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 136 256 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((248936597/250000000) ≤ Real.cos (12679/2048) ∧ Real.cos (12679/2048) ≤ (9957463881/10000000000)) ∧ ((-460682391/5000000000) ≤ Real.sin (12679/2048) ∧ Real.sin (12679/2048) ≤ (-921364781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (137/256) 137 256 (6431129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 136 256 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (137/256) 137 256 (185059/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 136 256 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (137/256) 137 256 (5513475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 136 256 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((3795175519/5000000000) ≤ Real.cos (1427/256) ∧ Real.cos (1427/256) ≤ (7590351039/10000000000)) ∧ ((-1302099399/2000000000) ≤ Real.sin (1427/256) ∧ Real.sin (1427/256) ≤ (-3255248497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (137/256) 137 256 (2588337/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 136 256 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((903298869/1250000000) ≤ Real.cos (1563/2048) ∧ Real.cos (1563/2048) ≤ (7226390953/10000000000)) ∧ ((3456127667/5000000000) ≤ Real.sin (1563/2048) ∧ Real.sin (1563/2048) ≤ (1382451067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (137/256) 137 256 (4892867/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 136 256 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-312943593/625000000) ≤ Real.cos (4291/2048) ∧ Real.cos (4291/2048) ≤ (-5007097487/10000000000)) ∧ ((8656152421/10000000000) ≤ Real.sin (4291/2048) ∧ Real.sin (4291/2048) ≤ (4328076211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (137/256) 137 256 (581195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 136 256 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-9855964747/10000000000) ≤ Real.cos (3391/1024) ∧ Real.cos (3391/1024) ≤ (-4927982373/5000000000)) ∧ ((-211392663/1250000000) ≤ Real.sin (3391/1024) ∧ Real.sin (3391/1024) ≤ (-1691141303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (137/256) 137 256 (2219009/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 136 256 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (137/256) 137 256 (531491/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 136 256 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((6841454097/10000000000) ≤ Real.cos (5597/1024) ∧ Real.cos (5597/1024) ≤ (3420727049/5000000000)) ∧ ((-7293456371/10000000000) ≤ Real.sin (5597/1024) ∧ Real.sin (5597/1024) ≤ (-729345637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (137/256) 137 256 (4086599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 136 256 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((2473225837/2500000000) ≤ Real.cos (75/512) ∧ Real.cos (75/512) ≤ (9892903349/10000000000)) ∧ ((729805339/5000000000) ≤ Real.sin (75/512) ∧ Real.sin (75/512) ≤ (1459610679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (137/256) 137 256 (3938465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 136 256 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((199434887/400000000) ≤ Real.cos (537/512) ∧ Real.cos (537/512) ≤ (311617011/625000000)) ∧ ((866839539/1000000000) ≤ Real.sin (537/512) ∧ Real.sin (537/512) ≤ (8668395391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (137/256) 137 256 (475595/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 136 256 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-399372611/1250000000) ≤ Real.cos (3883/2048) ∧ Real.cos (3883/2048) ≤ (-3194980887/10000000000)) ∧ ((9475869201/10000000000) ≤ Real.sin (3883/2048) ∧ Real.sin (3883/2048) ≤ (4737934601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (137/256) 137 256 (3683301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 136 256 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (137/256) 137 256 (3572339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 136 256 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-952758911/1000000000) ≤ Real.cos (3533/1024) ∧ Real.cos (3533/1024) ≤ (-9527589109/10000000000)) ∧ ((-3037276043/10000000000) ≤ Real.sin (3533/1024) ∧ Real.sin (3533/1024) ≤ (-1518638021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (137/256) 137 256 (433807/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 136 256 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (137/256) 137 256 (422061/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 136 256 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((170383077/1250000000) ≤ Real.cos (9931/2048) ∧ Real.cos (9931/2048) ≤ (1363064617/10000000000)) ∧ ((-1238333399/1250000000) ≤ Real.sin (9931/2048) ∧ Real.sin (9931/2048) ≤ (-9906667191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (137/256) 137 256 (822367/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 136 256 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((3539902161/5000000000) ≤ Real.cos (5631/1024) ∧ Real.cos (5631/1024) ≤ (7079804323/10000000000)) ∧ ((-3531160247/5000000000) ≤ Real.sin (5631/1024) ∧ Real.sin (5631/1024) ≤ (-7062320493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (137/256) 137 256 (1604293/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((22:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3247567/16777216) :=
  rpow_hi 22 (by norm_num) (17/32) 136 256 (3247567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((4933669151/5000000000) ≤ Real.cos (6267/1024) ∧ Real.cos (6267/1024) ≤ (9867338303/10000000000)) ∧ ((-324692767/2000000000) ≤ Real.sin (6267/1024) ∧ Real.sin (6267/1024) ≤ (-811731917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (137/256) 137 256 (3133159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((23:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3171775/16777216) :=
  rpow_hi 23 (by norm_num) (17/32) 136 256 (3171775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((2270190529/2500000000) ≤ Real.cos (885/2048) ∧ Real.cos (885/2048) ≤ (9080762117/10000000000)) ∧ ((4188049591/10000000000) ≤ Real.sin (885/2048) ∧ Real.sin (885/2048) ≤ (523506199/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (137/256) 137 256 (765651/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((24:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1550433/8388608) :=
  rpow_hi 24 (by norm_num) (17/32) 136 256 (1550433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((5382463251/10000000000) ≤ Real.cos (2053/2048) ∧ Real.cos (2053/2048) ≤ (1345615813/2500000000)) ∧ ((8427875731/10000000000) ≤ Real.sin (2053/2048) ∧ Real.sin (2053/2048) ≤ (2106968933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (137/256) 137 256 (374553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((25:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3034343/16777216) :=
  rpow_hi 25 (by norm_num) (17/32) 136 256 (3034343/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((41003843/2000000000) ≤ Real.cos (3175/2048) ∧ Real.cos (3175/2048) ≤ (12813701/625000000)) ∧ ((1999579627/2000000000) ≤ Real.sin (3175/2048) ∧ Real.sin (3175/2048) ≤ (1249737267/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (137/256) 137 256 (1467093/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((26:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2971773/16777216) :=
  rpow_hi 26 (by norm_num) (17/32) 136 256 (2971773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-2412955471/2500000000) ≤ Real.cos (109/32) ∧ Real.cos (109/32) ≤ (-9651821883/10000000000)) ∧ ((-653946401/2500000000) ≤ Real.sin (109/32) ∧ Real.sin (109/32) ≤ (-2615785603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-75120551/80000000) ≤ Real.cos (5715/2048) ∧ Real.cos (5715/2048) ≤ (-4695034437/5000000000)) ∧ ((859745839/2500000000) ≤ Real.sin (5715/2048) ∧ Real.sin (5715/2048) ≤ (3438983357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((9962691541/10000000000) ≤ Real.cos (12691/2048) ∧ Real.cos (12691/2048) ≤ (4981345771/5000000000)) ∧ ((-172600957/2000000000) ≤ Real.sin (12691/2048) ∧ Real.sin (12691/2048) ≤ (-53937799/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-1193213727/2500000000) ≤ Real.cos (1059/512) ∧ Real.cos (1059/512) ≤ (-4772854907/10000000000)) ∧ ((8787482917/10000000000) ≤ Real.sin (1059/512) ∧ Real.sin (1059/512) ≤ (4393741459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((238682229/312500000) ≤ Real.cos (11431/2048) ∧ Real.cos (11431/2048) ≤ (7637831329/10000000000)) ∧ ((-1613682369/2500000000) ≤ Real.sin (11431/2048) ∧ Real.sin (11431/2048) ≤ (-258189179/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((448260561/625000000) ≤ Real.cos (1579/2048) ∧ Real.cos (1579/2048) ≤ (7172168977/10000000000)) ∧ ((3484249997/5000000000) ≤ Real.sin (1579/2048) ∧ Real.sin (1579/2048) ≤ (1393699999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-1352500301/5000000000) ≤ Real.cos (4545/1024) ∧ Real.cos (4545/1024) ≤ (-2705000601/10000000000)) ∧ ((-481359979/500000000) ≤ Real.sin (4545/1024) ∧ Real.sin (4545/1024) ≤ (-9627199579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((6901759091/10000000000) ≤ Real.cos (11211/2048) ∧ Real.cos (11211/2048) ≤ (1725439773/2500000000)) ∧ ((-361820817/500000000) ≤ Real.sin (11211/2048) ∧ Real.sin (11211/2048) ≤ (-7236416339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((981898703/2000000000) ≤ Real.cos (1083/1024) ∧ Real.cos (1083/1024) ≤ (1227373379/2500000000)) ∧ ((2177970291/2500000000) ≤ Real.sin (1083/1024) ∧ Real.sin (1083/1024) ≤ (1742376233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-2551919559/5000000000) ≤ Real.cos (4277/1024) ∧ Real.cos (4277/1024) ≤ (-5103839117/10000000000)) ∧ ((-8599466627/10000000000) ≤ Real.sin (4277/1024) ∧ Real.sin (4277/1024) ≤ (-4299733313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((9123393/62500000) ≤ Real.cos (9951/2048) ∧ Real.cos (9951/2048) ≤ (1459742881/10000000000)) ∧ ((-9892883843/10000000000) ≤ Real.sin (9951/2048) ∧ Real.sin (9951/2048) ≤ (-4946441921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((4518670809/5000000000) ≤ Real.cos (453/1024) ∧ Real.cos (453/1024) ≤ (9037341619/10000000000)) ∧ ((2140470537/5000000000) ≤ Real.sin (453/1024) ∧ Real.sin (453/1024) ≤ (171237643/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((264581031/500000000) ≤ Real.cos (2075/2048) ∧ Real.cos (2075/2048) ≤ (5291620621/10000000000)) ∧ ((8485207787/10000000000) ≤ Real.sin (2075/2048) ∧ Real.sin (2075/2048) ≤ (2121301947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((19522031/2000000000) ≤ Real.cos (3197/2048) ∧ Real.cos (3197/2048) ≤ (24402539/2500000000)) ∧ ((9999523601/10000000000) ≤ Real.sin (3197/2048) ∧ Real.sin (3197/2048) ≤ (4999761801/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-4952050703/10000000000) ≤ Real.cos (2139/1024) ∧ Real.cos (2139/1024) ≤ (-2476025351/5000000000)) ∧ ((33936567/39062500) ≤ Real.sin (2139/1024) ∧ Real.sin (2139/1024) ≤ (8687761153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (2875519/16777216) ≤ (((27:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (137/256) 137 256 (2875519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((27:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (182049/1048576) :=
  rpow_hi 27 (by norm_num) (17/32) 136 256 (182049/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((-8554254031/10000000000) ≤ Real.cos (5319/2048) ∧ Real.cos (5319/2048) ≤ (-855425403/1000000000)) ∧ ((517926037/1000000000) ≤ Real.sin (5319/2048) ∧ Real.sin (5319/2048) ≤ (5179260371/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp167 : (1377/8192) ≤ (((28:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (137/256) 137 256 (1377/8192) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((28:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (357131/2097152) :=
  rpow_hi 28 (by norm_num) (17/32) 136 256 (357131/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 138 256 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((2:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5788845/8388608) :=
  rpow_hi 2 (by norm_num) (137/256) 137 256 (5788845/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 138 256 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((3:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (9319349/16777216) :=
  rpow_hi 3 (by norm_num) (137/256) 137 256 (9319349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 138 256 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((4:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3994789/8388608) :=
  rpow_hi 4 (by norm_num) (137/256) 137 256 (3994789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 138 256 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((5:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (7090255/16777216) :=
  rpow_hi 5 (by norm_num) (137/256) 137 256 (7090255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 138 256 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((6:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3215567/8388608) :=
  rpow_hi 6 (by norm_num) (137/256) 137 256 (3215567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 138 256 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((7:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5921893/16777216) :=
  rpow_hi 7 (by norm_num) (137/256) 137 256 (5921893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 138 256 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((8:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (689185/2097152) :=
  rpow_hi 8 (by norm_num) (137/256) 137 256 (689185/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 138 256 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((9:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5176679/16777216) :=
  rpow_hi 9 (by norm_num) (137/256) 137 256 (5176679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 138 256 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((10:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (611609/2097152) :=
  rpow_hi 10 (by norm_num) (137/256) 137 256 (611609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 138 256 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((11:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4649565/16777216) :=
  rpow_hi 11 (by norm_num) (137/256) 137 256 (4649565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 138 256 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((12:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4438023/16777216) :=
  rpow_hi 12 (by norm_num) (137/256) 137 256 (4438023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 138 256 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((13:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4251933/16777216) :=
  rpow_hi 13 (by norm_num) (137/256) 137 256 (4251933/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 138 256 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((14:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1021651/4194304) :=
  rpow_hi 14 (by norm_num) (137/256) 137 256 (1021651/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 138 256 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((15:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1969235/8388608) :=
  rpow_hi 15 (by norm_num) (137/256) 137 256 (1969235/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 138 256 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((16:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3804765/16777216) :=
  rpow_hi 16 (by norm_num) (137/256) 137 256 (3804765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 138 256 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((17:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1841653/8388608) :=
  rpow_hi 17 (by norm_num) (137/256) 137 256 (1841653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 138 256 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((18:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (446543/2097152) :=
  rpow_hi 18 (by norm_num) (137/256) 137 256 (446543/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 138 256 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((19:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3470461/16777216) :=
  rpow_hi 19 (by norm_num) (137/256) 137 256 (3470461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 138 256 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((20:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3376493/16777216) :=
  rpow_hi 20 (by norm_num) (137/256) 137 256 (3376493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 138 256 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((21:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3289473/16777216) :=
  rpow_hi 21 (by norm_num) (137/256) 137 256 (3289473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (69/128) 138 256 (3170077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((22:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3208591/16777216) :=
  rpow_hi 22 (by norm_num) (137/256) 137 256 (3208591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (69/128) 138 256 (1547509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((23:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (783291/4194304) :=
  rpow_hi 23 (by norm_num) (137/256) 137 256 (783291/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (69/128) 138 256 (3024819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((24:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3062609/16777216) :=
  rpow_hi 24 (by norm_num) (137/256) 137 256 (3062609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (69/128) 138 256 (2958983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((25:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2996429/16777216) :=
  rpow_hi 25 (by norm_num) (137/256) 137 256 (2996429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (69/128) 138 256 (362135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((26:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2934191/16777216) :=
  rpow_hi 26 (by norm_num) (137/256) 137 256 (2934191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (69/128) 138 256 (177421/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((27:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (718881/4194304) :=
  rpow_hi 27 (by norm_num) (137/256) 137 256 (718881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-9403430729/10000000000) ≤ Real.cos (5723/2048) ∧ Real.cos (5723/2048) ≤ (-1175428841/1250000000)) ∧ ((425284657/1250000000) ≤ Real.sin (5723/2048) ∧ Real.sin (5723/2048) ≤ (3402277257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((1722366721/2000000000) ≤ Real.cos (273/512) ∧ Real.cos (273/512) ≤ (4305916803/5000000000)) ∧ ((5082944219/10000000000) ≤ Real.sin (273/512) ∧ Real.sin (273/512) ≤ (254147211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-8718998019/10000000000) ≤ Real.cos (3741/1024) ∧ Real.cos (3741/1024) ≤ (-4359499009/5000000000)) ∧ ((-195873729/400000000) ≤ Real.sin (3741/1024) ∧ Real.sin (3741/1024) ≤ (-612105403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((249189429/250000000) ≤ Real.cos (12703/2048) ∧ Real.cos (12703/2048) ≤ (9967577161/10000000000)) ∧ ((-402307579/5000000000) ≤ Real.sin (12703/2048) ∧ Real.sin (12703/2048) ≤ (-804615157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-2456859157/2500000000) ≤ Real.cos (6815/2048) ∧ Real.cos (6815/2048) ≤ (-9827436627/10000000000)) ∧ ((-924863413/5000000000) ≤ Real.sin (6815/2048) ∧ Real.sin (6815/2048) ≤ (-73989073/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-2624995051/10000000000) ≤ Real.cos (9107/2048) ∧ Real.cos (9107/2048) ≤ (-52499901/200000000)) ∧ ((-9649321271/10000000000) ≤ Real.sin (9107/2048) ∧ Real.sin (9107/2048) ≤ (-964932127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((6965093017/10000000000) ≤ Real.cos (11229/2048) ∧ Real.cos (11229/2048) ≤ (3482546509/5000000000)) ∧ ((-7175477633/10000000000) ≤ Real.sin (11229/2048) ∧ Real.sin (11229/2048) ≤ (-56058419/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((986492041/1000000000) ≤ Real.cos (337/2048) ∧ Real.cos (337/2048) ≤ (9864920411/10000000000)) ∧ ((25595187/156250000) ≤ Real.sin (337/2048) ∧ Real.sin (337/2048) ≤ (1638091969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-4733226949/5000000000) ≤ Real.cos (3553/1024) ∧ Real.cos (3553/1024) ≤ (-9466453897/10000000000)) ∧ ((-3222770641/10000000000) ≤ Real.sin (3553/1024) ∧ Real.sin (3553/1024) ≤ (-40284633/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-2507697113/5000000000) ≤ Real.cos (8575/2048) ∧ Real.cos (8575/2048) ≤ (-200615769/400000000)) ∧ ((-8651347917/10000000000) ≤ Real.sin (8575/2048) ∧ Real.sin (8575/2048) ≤ (-2162836979/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((780552533/5000000000) ≤ Real.cos (2493/512) ∧ Real.cos (2493/512) ≤ (1561105067/10000000000)) ∧ ((-4938697981/5000000000) ≤ Real.sin (2493/512) ∧ Real.sin (2493/512) ≤ (-9877395961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((7223138189/10000000000) ≤ Real.cos (1413/256) ∧ Real.cos (1413/256) ≤ (722313819/1000000000)) ∧ ((-3457827161/5000000000) ≤ Real.sin (1413/256) ∧ Real.sin (1413/256) ≤ (-6915654321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((4949623669/5000000000) ≤ Real.cos (12577/2048) ∧ Real.cos (12577/2048) ≤ (9899247339/10000000000)) ∧ ((-1415945669/10000000000) ≤ Real.sin (12577/2048) ∧ Real.sin (12577/2048) ≤ (-353986417/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((4496485459/5000000000) ≤ Real.cos (927/2048) ∧ Real.cos (927/2048) ≤ (8992970919/10000000000)) ∧ ((4373382451/10000000000) ≤ Real.sin (927/2048) ∧ Real.sin (927/2048) ≤ (1093345613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((1040867487/2000000000) ≤ Real.cos (131/128) ∧ Real.cos (131/128) ≤ (1301084359/2500000000)) ∧ ((33355549/39062500) ≤ Real.sin (131/128) ∧ Real.sin (131/128) ≤ (1707804109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-1226271/1250000000) ≤ Real.cos (3219/2048) ∧ Real.cos (3219/2048) ≤ (-9810167/10000000000)) ∧ ((2499998797/2500000000) ≤ Real.sin (3219/2048) ∧ Real.sin (3219/2048) ≤ (9999995189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((-4036071/8000000) ≤ Real.cos (1075/512) ∧ Real.cos (1075/512) ≤ (-5045088749/10000000000)) ∧ ((4317032531/5000000000) ≤ Real.sin (1075/512) ∧ Real.sin (1075/512) ≤ (8634065063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-861187889/1000000000) ≤ Real.cos (2671/1024) ∧ Real.cos (2671/1024) ≤ (-8611878889/10000000000)) ∧ ((5082867497/10000000000) ≤ Real.sin (2671/1024) ∧ Real.sin (2671/1024) ≤ (2541433749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-124884671/125000000) ≤ Real.cos (3173/1024) ∧ Real.cos (3173/1024) ≤ (-9990773679/10000000000)) ∧ ((214733141/5000000000) ≤ Real.sin (3173/1024) ∧ Real.sin (3173/1024) ≤ (429466283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp249 : (1383815/8388608) ≤ (((29:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (137/256) 137 256 (1383815/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((29:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (350535/2097152) :=
  rpow_hi 29 (by norm_num) (17/32) 136 256 (350535/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt251 : ((-2410058393/2500000000) ≤ Real.cos (6985/2048) ∧ Real.cos (6985/2048) ≤ (-9640233571/10000000000)) ∧ ((-2658175443/10000000000) ≤ Real.sin (6985/2048) ∧ Real.sin (6985/2048) ≤ (-1329087721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt252 : ((-588437791/625000000) ≤ Real.cos (2865/1024) ∧ Real.cos (2865/1024) ≤ (-1883000931/2000000000)) ∧ ((842529203/2500000000) ≤ Real.sin (2865/1024) ∧ Real.sin (2865/1024) ≤ (3370116813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt253 : ((429345599/500000000) ≤ Real.cos (551/1024) ∧ Real.cos (551/1024) ≤ (8586911981/10000000000)) ∧ ((1281233357/2500000000) ≤ Real.sin (551/1024) ∧ Real.sin (551/1024) ≤ (5124933429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt254 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt255 : ((9972120571/10000000000) ≤ Real.cos (12715/2048) ∧ Real.cos (12715/2048) ≤ (2493030143/2500000000)) ∧ ((-186549477/2500000000) ≤ Real.sin (12715/2048) ∧ Real.sin (12715/2048) ≤ (-746197907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt256 : ((-976805427/2000000000) ≤ Real.cos (2131/1024) ∧ Real.cos (2131/1024) ≤ (-2442013567/5000000000)) ∧ ((8726183527/10000000000) ≤ Real.sin (2131/1024) ∧ Real.sin (2131/1024) ≤ (1090772941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-6915686497/10000000000) ≤ Real.cos (8087/2048) ∧ Real.cos (8087/2048) ≤ (-216115203/312500000)) ∧ ((-902888423/1250000000) ≤ Real.sin (8087/2048) ∧ Real.sin (8087/2048) ≤ (-7223107383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((7728462533/10000000000) ≤ Real.cos (2865/512) ∧ Real.cos (2865/512) ≤ (3864231267/5000000000)) ∧ ((-6345933097/10000000000) ≤ Real.sin (2865/512) ∧ Real.sin (2865/512) ≤ (-793241637/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt259 : ((141317423/200000000) ≤ Real.cos (805/1024) ∧ Real.cos (805/1024) ≤ (7065871151/10000000000)) ∧ ((442266291/625000000) ≤ Real.sin (805/1024) ∧ Real.sin (805/1024) ≤ (7076260657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt260 : ((-1303187467/2500000000) ≤ Real.cos (1085/512) ∧ Real.cos (1085/512) ≤ (-5212749867/10000000000)) ∧ ((8533887673/10000000000) ≤ Real.sin (1085/512) ∧ Real.sin (1085/512) ≤ (4266943837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt261 : ((-9811744059/10000000000) ≤ Real.cos (427/128) ∧ Real.cos (427/128) ≤ (-4905872029/5000000000)) ∧ ((-965618783/5000000000) ≤ Real.sin (427/128) ∧ Real.sin (427/128) ≤ (-386247513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt262 : ((-2540086269/10000000000) ≤ Real.cos (9125/2048) ∧ Real.cos (9125/2048) ≤ (-635021567/2500000000)) ∧ ((-9672019529/10000000000) ≤ Real.sin (9125/2048) ∧ Real.sin (9125/2048) ≤ (-1209002441/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt263 : ((702788891/1000000000) ≤ Real.cos (11247/2048) ∧ Real.cos (11247/2048) ≤ (7027888911/10000000000)) ∧ ((-7113984641/10000000000) ≤ Real.sin (11247/2048) ∧ Real.sin (11247/2048) ≤ (-11115601/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt264 : ((2462535571/2500000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (1970028457/2000000000)) ∧ ((215591373/1250000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (344946197/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt265 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt266 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt267 : ((-9137206349/10000000000) ≤ Real.cos (5577/2048) ∧ Real.cos (5577/2048) ≤ (-2284301587/2500000000)) ∧ ((2031714801/5000000000) ≤ Real.sin (5577/2048) ∧ Real.sin (5577/2048) ≤ (4063429603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-9434530637/10000000000) ≤ Real.cos (3563/1024) ∧ Real.cos (3563/1024) ≤ (-2358632659/2500000000)) ∧ ((-1657530669/5000000000) ≤ Real.sin (3563/1024) ∧ Real.sin (3563/1024) ≤ (-3315061337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((-2465335299/5000000000) ≤ Real.cos (8595/2048) ∧ Real.cos (8595/2048) ≤ (-4930670597/10000000000)) ∧ ((-543744567/625000000) ≤ Real.sin (8595/2048) ∧ Real.sin (8595/2048) ≤ (-8699913071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((1657488039/10000000000) ≤ Real.cos (1249/256) ∧ Real.cos (1249/256) ≤ (41437201/250000000)) ∧ ((-197233601/200000000) ≤ Real.sin (1249/256) ∧ Real.sin (1249/256) ≤ (-9861680049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((7293669691/10000000000) ≤ Real.cos (11325/2048) ∧ Real.cos (11325/2048) ≤ (1823417423/2500000000)) ∧ ((-1710306669/2500000000) ≤ Real.sin (11325/2048) ∧ Real.sin (11325/2048) ≤ (-273649067/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((4956622823/5000000000) ≤ Real.cos (6299/1024) ∧ Real.cos (6299/1024) ≤ (9913245647/10000000000)) ∧ ((-82147941/625000000) ≤ Real.sin (6299/1024) ∧ Real.sin (6299/1024) ≤ (-262873411/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((4472736631/5000000000) ≤ Real.cos (949/2048) ∧ Real.cos (949/2048) ≤ (8945473263/10000000000)) ∧ ((4469732443/10000000000) ≤ Real.sin (949/2048) ∧ Real.sin (949/2048) ≤ (1117433111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((2556155583/5000000000) ≤ Real.cos (1059/1024) ∧ Real.cos (1059/1024) ≤ (5112311167/10000000000)) ∧ ((2148608191/2500000000) ≤ Real.sin (1059/1024) ∧ Real.sin (1059/1024) ≤ (1718886553/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-5137544627/10000000000) ≤ Real.cos (2161/1024) ∧ Real.cos (2161/1024) ≤ (-2568772313/5000000000)) ∧ ((4289686329/5000000000) ≤ Real.sin (2161/1024) ∧ Real.sin (2161/1024) ≤ (8579372659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-225932587/250000000) ≤ Real.cos (1835/512) ∧ Real.cos (1835/512) ≤ (-9037303479/10000000000)) ∧ ((-4281021587/10000000000) ≤ Real.sin (1835/512) ∧ Real.sin (1835/512) ≤ (-2140510793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp280 : (2717871/16777216) ≤ (((30:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (137/256) 137 256 (2717871/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((30:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1377113/8388608) :=
  rpow_hi 30 (by norm_num) (17/32) 136 256 (1377113/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (69/128) 138 256 (1391813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((28:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2820101/16777216) :=
  rpow_hi 28 (by norm_num) (137/256) 137 256 (2820101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (69/128) 138 256 (2731465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((29:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2767635/16777216) :=
  rpow_hi 29 (by norm_num) (137/256) 137 256 (2767635/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (139/256) 139 256 (11515159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 138 256 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (139/256) 139 256 (2309925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 138 256 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (139/256) 139 256 (3951755/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 138 256 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (139/256) 139 256 (3500829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 138 256 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (139/256) 139 256 (1585433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 138 256 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (139/256) 139 256 (2916271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 138 256 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (139/256) 139 256 (5424629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 138 256 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (139/256) 139 256 (5088571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 138 256 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (139/256) 139 256 (4805637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 138 256 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (139/256) 139 256 (1140817/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 138 256 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (139/256) 139 256 (1088173/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 138 256 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (139/256) 139 256 (4167573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 138 256 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (139/256) 139 256 (2001603/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 138 256 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (139/256) 139 256 (241001/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 138 256 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (139/256) 139 256 (116351/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 138 256 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (139/256) 139 256 (900667/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 138 256 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (139/256) 139 256 (109143/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 138 256 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (139/256) 139 256 (3391535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 138 256 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (139/256) 139 256 (1649191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 138 256 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (139/256) 139 256 (1606075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 138 256 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (139/256) 139 256 (3132031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp327 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 138 256 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (139/256) 139 256 (3057341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp329 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 138 256 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp330 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (139/256) 139 256 (746875/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 138 256 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp332 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (139/256) 139 256 (2922011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp333 : (((25:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (739747/4194304) :=
  rpow_hi 25 (by norm_num) (69/128) 138 256 (739747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp334 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (139/256) 139 256 (1430221/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp335 : (((26:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2897085/16777216) :=
  rpow_hi 26 (by norm_num) (69/128) 138 256 (2897085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (114445/8192) ≤ t) (h4 : t ≤ (14309/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114445/8192) ≤ t ∧ t ≤ (14309/1024) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (7932722907907635723/819200000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4959121503322486853/512000000000000000) := imul_nn (7932722907907635723/819200000000000000) (4959121503322486853/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3565299/1048576) (3567885/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3483/1024) (1293/1048576) (by norm_num) hx2
  have hc2r : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9661304441/10000000000) := cos_encl2 _ (3483/1024) (isub (-4833823271/5000000000) (-9661304441/10000000000) (imul_py (-4832239583/5000000000) (-9664471817/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-197961/625000000) (197961/625000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127835367/500000000) := sin_encl2 _ (3483/1024) (iadd (-51610877/200000000) (-127835367/500000000) (imul_py (-642156643/2500000000) (-1284312309/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-5958639/5000000000) (5958639/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4833823271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9661304441/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-51610877/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-127835367/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1640995461/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3270967943/5000000000) := imul_px (-1640995461/2500000000) (-3270967943/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-27376497/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-108201069/625000000) := imul_px (-27376497/156250000) (-108201069/625000000) hp2 hs2 (by norm_num)
  have hS2 : (859004539/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1729032057/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-27376497/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-108201069/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (12573068337651518621/819200000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15720043238564706691/1024000000000000000) := imul_nn (12573068337651518621/819200000000000000) (15720043238564706691/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2916267/1048576) (2920533/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1425/512) (2133/1048576) (by norm_num) hx3
  have hc3r : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2339368687/2500000000) := cos_encl2 _ (1425/512) (isub (-9371764623/10000000000) (-2339368687/2500000000) (imul_py (-4682314687/5000000000) (-9364609997/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-7135249/10000000000) (7135249/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (220419677/625000000) := sin_encl2 _ (1425/512) (iadd (3488608751/10000000000) (220419677/625000000) (imul_nn (1753829081/5000000000) (3507665421/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-19049411/10000000000) (19049411/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9371764623/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2339368687/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3488608751/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (220419677/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2536731749/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1008806453/2000000000) := imul_px (-2536731749/5000000000) (-1008806453/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (94024593/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (477302293/2500000000) := imul_nn (94024593/500000000) (477302293/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-818722671/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1585968151/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (32099013/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (44498017/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (15865445815825914831/819200000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (991824300663862051/51200000000000000) := imul_nn (15865445815825914831/819200000000000000) (991824300663862051/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271081/524288) (273687/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (133/256) (1303/524288) (by norm_num) hx4
  have hc4r : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8692858697/10000000000) := cos_encl2 _ (133/256) (isub (8668154431/10000000000) (8692858697/10000000000) (imul_nn (8680493159/10000000000) (8680519969/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1542341/1250000000) (1542341/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986306413/10000000000) := sin_encl2 _ (133/256) (iadd (988628823/2000000000) (4986306413/10000000000) (imul_nn (4964717597/10000000000) (4964732931/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10786741/5000000000) (10786741/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8668154431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8692858697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (988628823/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4986306413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1987182531/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4007336577/10000000000) := imul_nn (1987182531/5000000000) (4007336577/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2266440847/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (71832699/312500000) := imul_nn (2266440847/10000000000) (71832699/312500000) hp4 hs4 (by norm_num)
  have hS4 : (58422993/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1210684213/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2394836899/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (619159609/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (36838424377682759463/1638400000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2302944708903227191/102400000000000000) := imul_nn (36838424377682759463/1638400000000000000) (2302944708903227191/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3811397/1048576) (3817403/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3725/1024) (3003/1048576) (by norm_num) hx5
  have hc5r : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8780775569/10000000000) := cos_encl2 _ (3725/1024) (isub (-2202018977/2500000000) (-8780775569/10000000000) (imul_py (-2198610943/2500000000) (-1758881541/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-1704017/1250000000) (1704017/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591851361/1250000000) := sin_encl2 _ (3725/1024) (iadd (-18692199/39062500) (-591851361/1250000000) (imul_py (-4760016677/10000000000) (-951999431/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25186267/10000000000) (25186267/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2202018977/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8780775569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-18692199/39062500) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-591851361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-716920373/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3551093153/10000000000) := imul_px (-716920373/2000000000) (-3551093153/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1947422749/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-382967413/2000000000) := imul_px (-1947422749/10000000000) (-382967413/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-249536429/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1129724727/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8948283/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (561801371/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (41011582491139572569/1638400000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5127657249039394801/204800000000000000) := imul_nn (41011582491139572569/1638400000000000000) (5127657249039394801/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3241109/524288) (3244395/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12667/2048) (1643/524288) (by norm_num) hx6
  have hc6r : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954964497/10000000000) := cos_encl2 _ (12667/2048) (isub (1989755071/2000000000) (9954964497/10000000000) (imul_nn (2487961373/2500000000) (248797359/250000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3070137/10000000000) (3070137/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-948501349/10000000000) := sin_encl2 _ (12667/2048) (iadd (-1010880133/10000000000) (-948501349/10000000000) (imul_py (-979693147/10000000000) (-195937667/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-15593493/5000000000) (15593493/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1989755071/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9954964497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1010880133/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-948501349/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3631277007/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3659059501/10000000000) := imul_nn (3631277007/10000000000) (3659059501/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-371560397/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-346200513/10000000000) := imul_px (-371560397/10000000000) (-346200513/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1191797431/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1264667387/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (75853753/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (107800429/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (44539937401705680931/1638400000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6961007080711305759/256000000000000000) := imul_nn (44539937401705680931/1638400000000000000) (6961007080711305759/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2151967/1048576) (2159073/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2105/1024) (3553/1048576) (by norm_num) hx7
  have hc7r : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4630908229/10000000000) := cos_encl2 _ (2105/1024) (isub (-4690891903/10000000000) (-4630908229/10000000000) (imul_py (-932182689/2000000000) (-4660886687/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-14989229/5000000000) (14989229/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8863159103/10000000000) := sin_encl2 _ (2105/1024) (iadd (2207880547/2500000000) (8863159103/10000000000) (imul_nn (35389261/40000000) (8847366041/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-7896531/5000000000) (7896531/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4690891903/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4630908229/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2207880547/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8863159103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1581936723/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1549881019/10000000000) := imul_px (-1581936723/10000000000) (-1549881019/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (738937587/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (23911797/80000000) := imul_nn (738937587/2500000000) (23911797/80000000) hp7 hs7 (by norm_num)
  have hS7 : (801658139/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (195890751/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3031604101/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3204575483/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (47596337447488364989/1638400000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29754729019909522643/1024000000000000000) := imul_nn (47596337447488364989/1638400000000000000) (29754729019909522643/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4108063/1048576) (4115681/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8031/2048) (3809/1048576) (by norm_num) hx8
  have hc8r : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1416998997/2000000000) := cos_encl2 _ (8031/2048) (isub (-3568062577/5000000000) (-1416998997/2000000000) (imul_py (-7110583527/10000000000) (-1777634153/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25541627/10000000000) (25541627/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1401090823/2000000000) := sin_encl2 _ (8031/2048) (iadd (-7057159543/10000000000) (-1401090823/2000000000) (imul_py (-281253201/400000000) (-7031283633/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-12914759/5000000000) (12914759/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3568062577/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1416998997/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7057159543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1401090823/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1116791973/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-274954771/1250000000) := imul_px (-1116791973/5000000000) (-274954771/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-2208867967/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1087471783/5000000000) := imul_px (-2208867967/10000000000) (-1087471783/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1431925807/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1220184413/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (411368067/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1029631917/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (12573068337656828869/409600000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31440086477116721299/1024000000000000000) := imul_nn (12573068337656828869/409600000000000000) (31440086477116721299/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2916731/524288) (2920581/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11401/2048) (1925/524288) (by norm_num) hx9
  have hc9r : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7566571291/10000000000) := cos_encl2 _ (11401/2048) (isub (3759152507/5000000000) (7566571291/10000000000) (imul_nn (1885603183/2500000000) (7542463573/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-12053859/5000000000) (12053859/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1634544437/2500000000) := sin_encl2 _ (11401/2048) (iadd (-6593608523/10000000000) (-1634544437/2500000000) (imul_py (-1313183053/2000000000) (-3282935503/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-13846629/5000000000) (13846629/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3759152507/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7566571291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6593608523/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1634544437/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (436906261/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (55437737/250000000) := imul_nn (436906261/2000000000) (55437737/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1932366569/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-474935971/2500000000) := imul_px (-1932366569/10000000000) (-474935971/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (376302749/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (997325067/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-221926087/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-870111967/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (5270387019351929479/163840000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16473845047832283921/512000000000000000) := imul_nn (5270387019351929479/163840000000000000) (16473845047832283921/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (394243/524288) (398333/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (387/512) (2045/524288) (by norm_num) hx10
  have hc10r : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651788911/5000000000) := cos_encl2 _ (387/512) (isub (7250013909/10000000000) (3651788911/5000000000) (imul_nn (7276768187/10000000000) (909602943/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-13377139/5000000000) (13377139/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6887526193/10000000000) := sin_encl2 _ (387/512) (iadd (3415353553/5000000000) (6887526193/10000000000) (imul_nn (10717329/15625000) (6859142739/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-14191727/5000000000) (14191727/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7250013909/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3651788911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3415353553/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (6887526193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (992678423/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (504524373/2500000000) := imul_nn (992678423/5000000000) (504524373/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1870533117/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (475783913/2500000000) := imul_nn (1870533117/10000000000) (475783913/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (342245293/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3015422559/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (380451341/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (206604737/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (27442712449530233413/819200000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34311483458484654267/1024000000000000000) := imul_nn (27442712449530233413/819200000000000000) (34311483458484654267/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (546155/262144) (548245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (4275/2048) (1045/262144) (by norm_num) hx11
  have hc11r : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4904618523/10000000000) := cos_encl2 _ (4275/2048) (isub (-2486990297/5000000000) (-4904618523/10000000000) (imul_py (-2469659591/5000000000) (-987855987/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-8665353/2500000000) (8665353/2500000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2178673927/2500000000) := sin_encl2 _ (4275/2048) (iadd (1084405853/1250000000) (2178673927/2500000000) (imul_nn (4347468361/5000000000) (869500581/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-9844949/5000000000) (9844949/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2486990297/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-4904618523/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1084405853/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2178673927/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-651566763/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1272980169/10000000000) := imul_px (-651566763/5000000000) (-1272980169/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2251636313/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1141581871/5000000000) := imul_nn (2251636313/10000000000) (1141581871/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (717414409/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (174244239/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (602507799/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3316187427/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (56877028306976085007/1638400000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35556529251829269937/1024000000000000000) := imul_nn (56877028306976085007/1638400000000000000) (35556529251829269937/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3459307/1048576) (3468053/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6765/2048) (4373/1048576) (by norm_num) hx12
  have hc12r : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-38526819/39062500) := cos_encl2 _ (6765/2048) (isub (-4938187083/5000000000) (-38526819/39062500) (imul_py (-986966283/1000000000) (-9869577/10000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-838917/1250000000) (838917/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-39202429/250000000) := sin_encl2 _ (6765/2048) (iadd (-206304049/1250000000) (-39202429/250000000) (imul_py (-804635887/5000000000) (-804628889/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20580309/5000000000) (20580309/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4938187083/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-38526819/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-206304049/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-39202429/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-98590223/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2437605523/10000000000) := imul_px (-98590223/400000000) (-2437605523/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-82376637/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-193777469/5000000000) := imul_px (-82376637/2000000000) (-193777469/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1029926757/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-695163133/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (260065581/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2928632489/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (58709125842915650511/1638400000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3670186035592991087/102400000000000000) := imul_nn (58709125842915650511/1638400000000000000) (3670186035592991087/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2315797/524288) (2320363/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9055/2048) (2283/524288) (by norm_num) hx13
  have hc13r : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2827383713/10000000000) := cos_encl2 _ (9055/2048) (isub (-727709733/2500000000) (-2827383713/10000000000) (imul_py (-717281231/2500000000) (-2869097721/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-5214251/1250000000) (5214251/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1195872949/1250000000) := sin_encl2 _ (9055/2048) (iadd (-9592061493/10000000000) (-1195872949/1250000000) (imul_py (-4789783977/5000000000) (-9579477131/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-12493539/10000000000) (12493539/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-727709733/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2827383713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9592061493/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1195872949/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-694666923/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-334011473/5000000000) := imul_px (-694666923/10000000000) (-334011473/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2289129697/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2260381049/10000000000) := imul_px (-2289129697/10000000000) (-2260381049/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-21557421/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1363186079/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (311526113/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8353143/125000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (755067290219277131/20480000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4720283916184689871/128000000000000000) := imul_nn (755067290219277131/20480000000000000) (4720283916184689871/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5717455/1048576) (5726769/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1397/256) (4657/1048576) (by norm_num) hx14
  have hc14r : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6809745983/10000000000) := cos_encl2 _ (1397/256) (isub (1348872651/2000000000) (6809745983/10000000000) (imul_nn (6777021199/10000000000) (6777088039/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-4082243/1250000000) (4082243/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7323132523/10000000000) := sin_encl2 _ (1397/256) (iadd (-1845850671/2500000000) (-7323132523/10000000000) (imul_py (-1470660773/2000000000) (-3676615671/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-30098819/10000000000) (30098819/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1348872651/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6809745983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1845850671/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7323132523/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1528423403/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1559233973/10000000000) := imul_nn (1528423403/10000000000) (1559233973/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1690584689/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-33191709/200000000) := imul_px (-1690584689/10000000000) (-33191709/200000000) hp14 hs14 (by norm_num)
  have hS14 : (-196170277/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (98023947/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-86191161/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-99133401/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (61984561053006991919/1638400000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (151365196592126231/4000000000000000) := imul_nn (61984561053006991919/1638400000000000000) (151365196592126231/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (139665/1048576) (149103/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (141/1024) (4719/1048576) (by norm_num) hx15
  have hc15r : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477881739/2500000000) := cos_encl2 _ (141/1024) (isub (9899072121/10000000000) (2477881739/2500000000) (imul_nn (9905249383/10000000000) (4952674847/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3088631/5000000000) (3088631/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (283436801/2000000000) := sin_encl2 _ (141/1024) (iadd (1328014247/10000000000) (283436801/2000000000) (imul_nn (54903687/400000000) (1372606077/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-5572241/1250000000) (5572241/1250000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9899072121/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2477881739/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1328014247/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (283436801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (539489387/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2183653133/10000000000) := imul_nn (539489387/2500000000) (2183653133/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (72375429/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (31222619/1000000000) := imul_nn (72375429/2500000000) (31222619/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (1961787271/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2379701027/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-54477843/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-33955391/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (31730891631662427269/819200000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9918243006635458221/256000000000000000) := imul_nn (31730891631662427269/819200000000000000) (9918243006635458221/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1085153/1048576) (1094943/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2129/2048) (4895/1048576) (by norm_num) hx16
  have hc16r : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2553162293/5000000000) := cos_encl2 _ (2129/2048) (isub (5025772497/10000000000) (2553162293/5000000000) (imul_nn (253301047/500000000) (5066076143/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-40248443/10000000000) (40248443/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1729083401/2000000000) := sin_encl2 _ (2129/2048) (iadd (8598023783/10000000000) (1729083401/2000000000) (imul_nn (8621673421/10000000000) (8621767367/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-11824819/5000000000) (11824819/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5025772497/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2553162293/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8598023783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1729083401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (52826893/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1085162639/10000000000) := imul_nn (52826893/500000000) (1085162639/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1807510717/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1837267367/10000000000) := imul_nn (1807510717/10000000000) (1837267367/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3018325131/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1732431833/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (717953857/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1158159547/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (16212355058020303091/409600000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40540449740113201299/1024000000000000000) := imul_nn (16212355058020303091/409600000000000000) (40540449740113201299/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (246655/131072) (247937/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (483/256) (641/131072) (by norm_num) hx17
  have hc17r : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-382551557/1250000000) := cos_encl2 _ (483/256) (isub (-3153417909/10000000000) (-382551557/1250000000) (imul_py (-606823/1953125) (-621379321/2000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-46484149/10000000000) (46484149/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4760148103/5000000000) := sin_encl2 _ (483/256) (iadd (474489699/500000000) (4760148103/5000000000) (imul_nn (475249413/500000000) (4752550963/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-379857/250000000) (379857/250000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3153417909/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-382551557/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (474489699/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4760148103/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-323914741/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-310901031/5000000000) := imul_px (-323914741/5000000000) (-310901031/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (385619491/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (391164681/2000000000) := imul_nn (385619491/2000000000) (391164681/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2370495649/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (710765401/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (165378207/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (389247869/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (8269714895807972767/204800000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2067916474187451577/51200000000000000) := imul_nn (8269714895807972767/204800000000000000) (2067916474187451577/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1405211/524288) (1410277/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (5499/2048) (2533/524288) (by norm_num) hx18
  have hc18r : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2238613747/2500000000) := cos_encl2 _ (5499/2048) (isub (-1799431291/2000000000) (-2238613747/2500000000) (imul_py (-89758581/100000000) (-8975753343/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4259671/2000000000) (4259671/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2225881507/5000000000) := sin_encl2 _ (5499/2048) (iadd (4364981183/10000000000) (2225881507/5000000000) (imul_nn (4408346373/10000000000) (4305076/9765625) pt48.2 hd18.1 (by norm_num)) (imul_nx (-4336519/1000000000) (4336519/1000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1799431291/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2238613747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4364981183/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2225881507/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-447567243/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-880882701/5000000000) := imul_px (-447567243/2500000000) (-880882701/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (171759707/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (442909559/5000000000) := imul_nn (171759707/2000000000) (442909559/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (580226677/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (540648101/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3504849847/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (399980207/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (67395263794119106611/1638400000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5266497169113176353/128000000000000000) := imul_nn (67395263794119106611/1638400000000000000) (5266497169113176353/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1801167/524288) (1806385/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3523/1024) (2609/524288) (by norm_num) hx19
  have hc19r : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771013153/5000000000) := cos_encl2 _ (3523/1024) (isub (-149553841/156250000) (-4771013153/5000000000) (imul_py (-955679523/1000000000) (-95566769/100000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-7325297/5000000000) (7325297/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2896496159/10000000000) := sin_encl2 _ (3523/1024) (iadd (-2991647051/10000000000) (-2896496159/10000000000) (imul_py (-368011229/1250000000) (-1472026689/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47557219/10000000000) (47557219/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-149553841/156250000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4771013153/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2991647051/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2896496159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-461970351/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1821131737/10000000000) := imul_px (-461970351/2500000000) (-1821131737/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-577573029/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-69100903/1250000000) := imul_px (-577573029/10000000000) (-69100903/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1267654727/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-147967107/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1463638409/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1723497423/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (68569316009355738561/1638400000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42865933102296878083/1024000000000000000) := imul_nn (68569316009355738561/1638400000000000000) (42865933102296878083/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4353973/1048576) (4364363/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4257/1024) (5195/1048576) (by norm_num) hx20
  have hc20r : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5228645933/10000000000) := cos_encl2 _ (4257/1024) (isub (-664114503/1250000000) (-5228645933/10000000000) (imul_py (-5270813323/10000000000) (-2635374317/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-42102701/10000000000) (42102701/10000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-66186959/78125000) := sin_encl2 _ (4257/1024) (iadd (-8524261833/10000000000) (-66186959/78125000) (imul_py (-8498148441/10000000000) (-531127759/625000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-1632087/625000000) (1632087/625000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-664114503/1250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-5228645933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8524261833/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-66186959/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-498374843/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-48476313/500000000) := imul_px (-498374843/5000000000) (-48476313/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-31984527/200000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-785457597/5000000000) := imul_px (-31984527/200000000) (-785457597/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2264404413/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-341872359/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (332012617/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (469019913/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (69686074077029867609/1638400000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (272275447258733093/6400000000000000) := imul_nn (69686074077029867609/1638400000000000000) (272275447258733093/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2534303/524288) (2539617/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (4955/1024) (2657/524288) (by norm_num) hx21
  have hc21r : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1311686153/10000000000) := cos_encl2 _ (4955/1024) (isub (1211123053/10000000000) (1311686153/10000000000) (imul_nn (1261396503/10000000000) (1261412703/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-1005469/200000000) (1005469/200000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239200359/1250000000) := sin_encl2 _ (4955/1024) (iadd (-4963257751/5000000000) (-1239200359/1250000000) (imul_py (-4960061441/5000000000) (-2479998873/2500000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-319631/500000000) (319631/500000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1211123053/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1311686153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4963257751/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1239200359/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (218494051/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (59866909/2500000000) := imul_nn (218494051/10000000000) (59866909/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-1812231677/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-894237479/5000000000) := imul_px (-1812231677/10000000000) (-894237479/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1022955181/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1469894159/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-484181209/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (43802347/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (70750870714896910597/1638400000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (44229726465116978817/1024000000000000000) := imul_nn (70750870714896910597/1638400000000000000) (44229726465116978817/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5749919/1048576) (5760865/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11241/2048) (5473/1048576) (by norm_num) hx22
  have hc22r : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7044255491/10000000000) := cos_encl2 _ (11241/2048) (isub (87121039/125000000) (7044255491/10000000000) (imul_nn (3503460791/5000000000) (7007017029/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-18619231/5000000000) (18619231/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3548936787/5000000000) := sin_encl2 _ (11241/2048) (iadd (-3585558221/5000000000) (-3548936787/5000000000) (imul_py (-17836359/25000000) (-445902901/625000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-18286421/5000000000) (18286421/5000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (87121039/125000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7044255491/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3585558221/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3548936787/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1224897833/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1253044687/10000000000) := imul_nn (1224897833/10000000000) (1253044687/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-637805469/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-77964179/625000000) := imul_px (-637805469/5000000000) (-77964179/625000000) hp22 hs22 (by norm_num)
  have hS22 : (-821012529/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-3388273/156250000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1759792147/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-115982217/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (23717911/2500000000) (181200031/5000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-24590689289/10000000000) (-648124259/400000000) hT hI22 (by norm_num)
  have e3 := icmul (13473876163/5000000000) (13783491557/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (2451934681/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (11726276701/10000000000) := iadd (2451934681/10000000000) (11726276701/10000000000) (iadd (-4899163529/2000000000) (-15840706413/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2294505523/2000000000) (-3029460183/10000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (507422199/10000000000) (776783253/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-7015860159/2500000000) (-857605969/312500000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (759704007/500000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (12263279127/5000000000) := isub (759704007/500000000) (12263279127/5000000000) (isub (-3062327717/2500000000) (-1768441191/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-553101757/10000000000) (-535892801/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-891245943/500000000) (-3485394713/2000000000) hT hi22 (by norm_num)
  have hY := iadd (-18378020617/10000000000) (-8981433183/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4278058853/2500000000) (8754793177/5000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (545749253/10000000000) (563062641/10000000000) hM hi22 (by norm_num)
  have hYI := isub (16549172771/10000000000) (16963837101/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1955107049943/10000000000) (-97707349129/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (16371488571/10000000000) (2183380127/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-48996730029/2000000000) (-14960190027/625000000) hw hr22 (by norm_num)
  have g2 := imul_px (-1114057429/5000000000) (-255277933/1250000000) hwi hi22 (by norm_num)
  have hZ := iadd (-247211765003/10000000000) (-30175657987/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2005340087/10000000000) (437739659/2000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (243765544227/10000000000) (249395593787/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-2473902537/100000000) (-60394211483/2500000000) g3 g4 (by norm_num)
  have hPR2 : (10496959663/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (5000218283/2500000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2887538647/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (15336908059/10000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10496959663/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2887538647/5000000000)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 22 σ t (143/256) (9/16) (14309/1024) (2984361/16777216) (10496959663/10000000000) (2887538647/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp64 rp65 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt63.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt63.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3342599397/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6662781617/10000000000) := imul_px (-3342599397/5000000000) (-6662781617/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-9008949/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-890385541/5000000000) := imul_px (-9008949/50000000) (-890385541/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1657400603/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3337218383/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-9008949/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-890385541/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp67 rp68 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt66.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt66.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt66.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt66.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5235441253/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1301443021/2500000000) := imul_px (-5235441253/10000000000) (-1301443021/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1918309601/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (973101307/5000000000) := imul_nn (1918309601/10000000000) (973101307/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1920640047/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1868553701/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (116519801/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (41357883/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt69.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt69.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt69.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt69.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4116461349/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (51879447/125000000) := imul_nn (4116461349/10000000000) (51879447/125000000) hp4 hc4 (by norm_num)
  have hi4 : (1187261161/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (481470649/2000000000) := imul_nn (1187261161/5000000000) (481470649/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1097910651/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2281802059/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2491042123/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2572784777/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt72.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3736010687/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3700929391/10000000000) := imul_px (-3736010687/10000000000) (-3700929391/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2053269529/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2019117629/10000000000) := imul_px (-2053269529/10000000000) (-2019117629/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-308037877/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-354781833/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (218886297/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (138416787/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp76 rp77 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (763167521/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3844856583/10000000000) := imul_nn (763167521/2000000000) (3844856583/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-183766361/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-42674237/1250000000) := imul_px (-183766361/5000000000) (-42674237/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (113782411/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2425729251/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (548749/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (53068313/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1688087141/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1654611383/10000000000) := imul_px (-1688087141/10000000000) (-1654611383/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3106817741/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (392711457/1250000000) := imul_nn (3106817741/10000000000) (392711457/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (587561079/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (192779467/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3177057613/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (838491227/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp82 rp83 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt81.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2348301017/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-578116789/2500000000) := imul_px (-2348301017/10000000000) (-578116789/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1839103/7812500) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2318212797/10000000000) := imul_px (-1839103/7812500) (-2318212797/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-880369969/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-192668661/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (823005773/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1035752111/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp85 rp86 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt84.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt84.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt84.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt84.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2334474767/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (296228429/1250000000) := imul_nn (2334474767/10000000000) (296228429/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2035023437/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-400006667/2000000000) := imul_px (-2035023437/10000000000) (-400006667/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (573734829/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (12944971/156250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1183611/9765625) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-120535153/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp88 rp89 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt87.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt87.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt87.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt87.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (209947897/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2134594581/10000000000) := imul_nn (209947897/1000000000) (2134594581/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2007502737/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1021259739/5000000000) := imul_nn (2007502737/10000000000) (1021259739/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2673213799/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (118522909/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (795485073/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (539119127/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp91 rp92 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-176322063/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-344462993/2500000000) := imul_px (-176322063/1250000000) (-344462993/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (29915609/125000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2427214987/10000000000) := imul_nn (29915609/125000000) (2427214987/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (252527459/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1585220753/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3188733793/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3505453241/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp94 rp95 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt93.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt93.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt93.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt93.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2634530501/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-26052247/100000000) := imul_px (-2634530501/10000000000) (-26052247/100000000) hp12 hc12 (by norm_num)
  have hi12 : (-462985859/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-54523273/1250000000) := imul_px (-462985859/10000000000) (-54523273/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-685946603/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1020003947/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1362873967/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3069267057/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt96.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt96.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt96.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt96.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-723808659/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-694940827/10000000000) := imul_px (-723808659/10000000000) (-694940827/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2461774633/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-486185917/2000000000) := imul_px (-2461774633/10000000000) (-486185917/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-419140373/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-857472387/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (263973301/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (9974023/156250000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp100 rp101 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt99.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt99.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt99.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt99.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1658373461/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (3383699/20000000) := imul_nn (1658373461/10000000000) (3383699/20000000) hp14 hc14 (by norm_num)
  have hi14 : (-1802585109/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-442242557/2500000000) := imul_px (-1802585109/10000000000) (-442242557/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-109332101/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-11547637/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-48081619/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-282658189/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp103 rp104 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt102.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt102.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt102.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt102.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1160376659/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1174336551/5000000000) := imul_nn (1160376659/5000000000) (1174336551/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (5185513/156250000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (35717191/1000000000) := imul_nn (5185513/156250000) (35717191/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (941712457/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (581394457/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-37710593/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-386730423/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp106 rp107 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt105.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt105.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt105.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt105.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1121239171/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (72035657/625000000) := imul_nn (1121239171/10000000000) (72035657/625000000) hp16 hc16 (by norm_num)
  have hi16 : (980186013/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1992734603/10000000000) := imul_nn (980186013/5000000000) (1992734603/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (600932817/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (173907417/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15072661/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1219273757/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt108.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt108.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt108.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt108.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-179849399/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-691376971/10000000000) := imul_px (-179849399/2500000000) (-691376971/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (259617259/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (526732313/2500000000) := imul_nn (259617259/1250000000) (526732313/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2285266489/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2786771369/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1415285561/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3326203009/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp112 rp113 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt111.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt111.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt111.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt111.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-973347953/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-957856319/5000000000) := imul_px (-973347953/5000000000) (-957856319/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (36418093/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (7520133/80000000) := imul_nn (36418093/400000000) (7520133/80000000) hp18 hs18 (by norm_num)
  have hS18 : (338570583/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (871058731/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3741023447/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2133109817/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp115 rp116 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt114.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt114.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt114.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt114.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-499189499/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1967720339/10000000000) := imul_px (-499189499/2500000000) (-1967720339/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-161336193/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-618581939/10000000000) := imul_px (-161336193/2500000000) (-618581939/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1658187413/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-137082701/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (123827147/400000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (729527539/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp118 rp119 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt117.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt117.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt117.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt117.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-266272017/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1035334987/10000000000) := imul_px (-266272017/2500000000) (-1035334987/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1746146913/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1715281993/10000000000) := imul_px (-1746146913/10000000000) (-1715281993/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2723275481/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-426399319/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (674765881/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (966177851/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp121 rp122 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt120.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt120.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt120.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt120.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (64287939/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (28066871/1000000000) := imul_nn (64287939/2500000000) (28066871/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-983511473/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-3105537/16000000) := imul_px (-983511473/5000000000) (-3105537/16000000) hp21 hs21 (by norm_num)
  have hS21 : (-98644949/400000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-370265577/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-38593199/625000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-8604923/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt123.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt123.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt123.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt123.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (673505631/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (688741147/5000000000) := imul_nn (673505631/5000000000) (688741147/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-687057693/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-671825177/5000000000) := imul_px (-687057693/5000000000) (-671825177/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1119112463/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-473845591/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-199160657/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1352255277/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp127 rp128 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt126.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt126.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt126.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt126.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (368216497/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (373417977/2000000000) := imul_nn (368216497/2000000000) (373417977/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-316916287/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-146652107/5000000000) := imul_px (-316916287/10000000000) (-146652107/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (360985011/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (696622147/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2308522857/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1645559491/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp130 rp131 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt129.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt129.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt129.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt129.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (206680217/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (841299183/5000000000) := imul_nn (206680217/1250000000) (841299183/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (47213981/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (97906003/1250000000) := imul_nn (47213981/625000000) (97906003/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (1187705879/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (153792133/500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1553099161/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-862311467/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp133 rp134 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt132.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt132.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt132.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt132.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (953238093/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (19632793/200000000) := imul_nn (953238093/10000000000) (19632793/200000000) hp25 hc25 (by norm_num)
  have hi25 : (750027977/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (305897271/2000000000) := imul_nn (750027977/5000000000) (305897271/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (3328649851/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (405748231/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-53043207/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (83396861/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp136 rp137 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373048795507024602119/8192000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (373048795507024602119/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619725/1048576) (1631475/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3175/2048) (5875/1048576) (by norm_num) hx26
  have hc26r : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (130517903/5000000000) := cos_encl2 _ (3175/2048) (isub (148999407/10000000000) (130517903/5000000000) (imul_nn (205015997/10000000000) (12813701/625000000) pt135.1 hd26.1 (by norm_num)) (imul_px (-5601659/1000000000) (5601659/1000000000) pt135.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999523413/5000000000) := sin_encl2 _ (3175/2048) (iadd (9996592519/10000000000) (4999523413/5000000000) (imul_nn (9997741209/10000000000) (1249737267/1250000000) pt135.2 hd26.1 (by norm_num)) (imul_px (-114869/1000000000) (114869/1000000000) pt135.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (130517903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4999523413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (1628667/625000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (23118829/5000000000) := imul_nn (1628667/625000000) (23118829/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (437078801/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (110696619/625000000) := imul_nn (437078801/2500000000) (110696619/625000000) hp26 hs26 (by norm_num)
  have hS26 : (3354708523/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (128241249/312500000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1695271997/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (304790099/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-384723747/2000000000) (-1559415289/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (23689108403/10000000000) (6816047177/2000000000) hT hI26 (by norm_num)
  have e3 := icmul (21172671/312500000) (300544777/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (1122150757/500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (4215374963/1250000000) := iadd (1122150757/500000000) (4215374963/1250000000) (iadd (5441372417/2500000000) (8130205149/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46877465093/10000000000) (57357401443/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-142870359/1250000000) (-49252287/625000000) hM hI26 (by norm_num)
  have f3 := icmul (5682024413/1250000000) (1439056047/312500000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (1615708181/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (13044169011/10000000000) := isub (1615708181/10000000000) (13044169011/10000000000) (isub (9533100337/2000000000) (11700072863/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-21673903/10000000000) (-1211321/1000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (24430314701/10000000000) (24755180037/10000000000) hT hi26 (by norm_num)
  have hY := iadd (12204320399/5000000000) (24743066827/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (182067157/5000000000) (12925209/200000000) hT hr26 (by norm_num)
  have v2 := imul_py (-830224643/10000000000) (-162538679/2000000000) hM hi26 (by norm_num)
  have hYI := isub (1176827709/10000000000) (1476485093/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956053906829/10000000000) (-977546811103/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8733520507/10000000000) (1228441/1250000) hT h2s (by norm_num)
  have g1 := imul_py (-4522167579/5000000000) (-5094714343/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (381723667/2500000000) (1740598597/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-751744049/1000000000) (-1677057873/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (11379197/5000000000) (11360047/2500000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-346445686509/10000000000) (-170905995247/5000000000) hw hi26 (by norm_num)
  have hZI := isub (42729343611/1250000000) (346491126697/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2009477473/2000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (4301585787/2000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1973089829/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (13566303641/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2009477473/2000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1973089829/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (17/32) (137/256) (114499/8192) (2971773/16777216) (2009477473/2000000000) (1973089829/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp64 rp65 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt138.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3340551293/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1331618219/2000000000) := imul_px (-3340551293/5000000000) (-1331618219/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-909569823/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2245001/12500000) := imul_px (-909569823/5000000000) (-2245001/12500000) hp2 hs2 (by norm_num)
  have hS2 : (1659448707/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (668381781/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-909569823/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2245001/12500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp67 rp68 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt139.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt139.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt139.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt139.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1048427661/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-260611119/500000000) := imul_px (-1048427661/2000000000) (-260611119/500000000) hp3 hc3 (by norm_num)
  have hi3 : (1900092257/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (120544451/625000000) := imul_nn (1900092257/10000000000) (120544451/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-1923240891/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-74812539/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (80952611/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8294401/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt140.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt140.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt140.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt140.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (82120799/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4139683583/10000000000) := imul_nn (82120799/200000000) (4139683583/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (478575833/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1212638829/5000000000) := imul_nn (478575833/2000000000) (1212638829/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2182799059/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (567342527/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (77307243/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1278994037/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt141.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt141.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt141.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt141.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3724905841/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-738010891/2000000000) := imul_px (-3724905841/10000000000) (-738010891/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1036497519/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2039276127/10000000000) := imul_px (-1036497519/5000000000) (-2039276127/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-771053391/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1420684347/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (200418369/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (518711947/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp76 rp77 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt142.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt142.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt142.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt142.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (238620411/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3846789419/10000000000) := imul_nn (238620411/625000000) (3846789419/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-172415621/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-319195467/10000000000) := imul_px (-172415621/5000000000) (-319195467/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1137909897/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (151631567/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7000687/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (623489/31250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt143.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt143.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt143.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt143.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-426929737/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1674573627/10000000000) := imul_px (-426929737/2500000000) (-1674573627/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3096232563/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3130933619/10000000000) := imul_nn (3096232563/10000000000) (3130933619/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (284050423/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (150306289/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3152238059/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3330450099/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp82 rp83 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt144.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt144.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt144.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt144.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-291528651/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-459298351/2000000000) := imul_px (-291528651/1250000000) (-459298351/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2369893753/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2334121073/10000000000) := imul_px (-2369893753/10000000000) (-2334121073/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-882064181/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-154496031/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (391172153/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (498164513/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp85 rp86 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt145.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt145.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt145.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt145.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (587255873/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (596176369/2500000000) := imul_nn (587255873/2500000000) (596176369/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2017920501/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-123910939/625000000) := imul_px (-2017920501/10000000000) (-123910939/625000000) hp9 hs9 (by norm_num)
  have hS9 : (58489513/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (419872583/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-247115239/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-493122999/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp88 rp89 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt146.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt146.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt146.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt146.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2083816897/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1059243533/5000000000) := imul_nn (2083816897/10000000000) (1059243533/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2024190617/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2058784077/10000000000) := imul_nn (2024190617/10000000000) (2058784077/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2668712027/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (369779029/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (394307211/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1072538079/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp91 rp92 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt147.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt147.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt147.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt147.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-714812521/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-349094627/2500000000) := imul_px (-714812521/5000000000) (-349094627/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (595532551/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (483280753/2000000000) := imul_nn (595532551/2500000000) (483280753/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (247817397/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (390463431/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1585372313/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (872235461/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp94 rp95 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt148.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt148.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt148.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt148.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1315508407/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2601555367/10000000000) := imul_px (-1315508407/5000000000) (-2601555367/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-483566197/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-3566513/78125000) := imul_px (-483566197/10000000000) (-3566513/78125000) hp12 hs12 (by norm_num)
  have hS12 : (-1391929829/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1039701643/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2687178429/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (151621409/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt149.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt149.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt149.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt149.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-703023529/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-67506149/1000000000) := imul_px (-703023529/10000000000) (-67506149/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2467410141/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2436900879/10000000000) := imul_px (-2467410141/10000000000) (-2436900879/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1047476679/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1714763133/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6867759/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (595527301/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp100 rp101 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt150.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt150.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt150.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt150.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1673052799/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (853350119/5000000000) := imul_nn (1673052799/10000000000) (853350119/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-894342111/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-438735173/2500000000) := imul_px (-894342111/5000000000) (-438735173/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-421900559/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1612579/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-784457967/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1159413391/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp103 rp104 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt151.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt151.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt151.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt151.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2317368357/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (293183339/1250000000) := imul_nn (2317368357/10000000000) (293183339/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (353378307/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (94739029/2500000000) := imul_nn (353378307/10000000000) (94739029/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (947733899/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2337403817/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1215537627/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-31218291/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp106 rp107 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt152.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt152.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt152.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt152.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (552049649/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (45395123/400000000) := imul_nn (552049649/5000000000) (45395123/400000000) hp16 hc16 (by norm_num)
  have hi16 : (1970446509/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2002489711/10000000000) := imul_nn (1970446509/10000000000) (2002489711/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (374945887/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (868070473/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (377454441/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (305508109/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt153.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt153.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt153.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt153.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-738723531/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-355401533/5000000000) := imul_px (-738723531/10000000000) (-355401533/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (64696629/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (525077321/2500000000) := imul_nn (64696629/312500000) (525077321/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (452168713/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1380739413/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (282520101/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (83058543/250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp112 rp113 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt154.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt154.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt154.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt154.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1955058033/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-9621747/50000000) := imul_px (-1955058033/10000000000) (-9621747/50000000) hp18 hc18 (by norm_num)
  have hi18 : (892760877/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (92179517/1000000000) := imul_nn (892760877/10000000000) (92179517/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (76446383/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (418564713/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3717961887/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (424413689/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp115 rp116 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt155.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt155.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt155.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt155.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-398103669/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-196143041/1000000000) := imul_px (-398103669/2000000000) (-196143041/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-664649923/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-39870613/625000000) := imul_px (-664649923/10000000000) (-39870613/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-1684732813/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-140537623/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (763327991/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1803103541/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp118 rp119 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt156.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt156.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt156.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt156.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1048278041/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1018245221/10000000000) := imul_px (-1048278041/10000000000) (-1018245221/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-351281067/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-345073699/2000000000) := imul_px (-351281067/2000000000) (-345073699/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1366505427/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-428509241/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1296906629/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1880838587/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp121 rp122 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt157.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt157.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt157.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt157.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (34534797/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (149838827/5000000000) := imul_nn (34534797/1250000000) (149838827/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-61386387/312500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-969091833/5000000000) := imul_px (-61386387/312500000) (-969091833/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1228366239/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1842868551/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-133491551/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-57345079/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt158.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt158.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt158.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt158.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (680456743/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (86956373/625000000) := imul_nn (680456743/5000000000) (86956373/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-272001829/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-66483943/500000000) := imul_px (-272001829/2000000000) (-66483943/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-68488687/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-451566583/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-20274669/100000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1387023939/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp127 rp128 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt159.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt159.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt159.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt159.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1844327887/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (37403653/200000000) := imul_nn (1844327887/10000000000) (37403653/200000000) hp23 hc23 (by norm_num)
  have hi23 : (-2375587/80000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-273405041/10000000000) := imul_px (-2375587/80000000) (-273405041/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (149701779/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1418616067/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-92976611/400000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-83021449/500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp130 rp131 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt160.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt160.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt160.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt160.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1645596923/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (334898561/2000000000) := imul_nn (1645596923/10000000000) (334898561/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (386394051/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (800004883/10000000000) := imul_nn (386394051/5000000000) (800004883/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1197052909/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (386638609/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1551627173/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-860424097/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp133 rp134 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt161.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt161.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt161.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt161.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (234188977/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (241367547/2500000000) := imul_nn (234188977/2500000000) (241367547/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (755127479/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (384973821/2500000000) := imul_nn (755127479/5000000000) (384973821/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (1665430863/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (202928953/500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-8274443/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (679471187/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp136 rp137 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt162.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt162.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt162.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt162.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (1455831/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (27206989/10000000000) := imul_nn (1455831/2000000000) (27206989/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (174870483/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (885663581/5000000000) := imul_nn (174870483/1000000000) (885663581/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3338140881/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4085786049/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (341466523/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2450798349/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2875519/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp164 rp165 h1 h2
  have hx27r : (47171253165065183077/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188729506458057428227/4096000000000000000) := imul_nn (47171253165065183077/1024000000000000000) (188729506458057428227/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (17067/8192) (17157/8192) hx27r (by norm_num)
  have hd27 := dtrig _ (2139/1024) (45/8192) (by norm_num) hx27
  have hc27r : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490425269/1000000000) := cos_encl2 _ (2139/1024) (isub (-4999774001/10000000000) (-490425269/1000000000) (imul_py (-4952050703/10000000000) (-1237993997/2500000000) pt163.1 hd27.1 (by norm_num)) (imul_px (-23861649/5000000000) (23861649/5000000000) pt163.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (435748179/500000000) := sin_encl2 _ (2139/1024) (iadd (8660427649/10000000000) (435748179/500000000) (imul_nn (2171907519/2500000000) (8687761153/10000000000) pt163.2 hd27.1 (by norm_num)) (imul_nx (-27202427/10000000000) (27202427/10000000000) pt163.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-490425269/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (435748179/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-434019021/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-8405609/100000000) := imul_px (-434019021/5000000000) (-8405609/100000000) hp27 hc27 (by norm_num)
  have hi27 : (296869567/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1513052373/10000000000) := imul_nn (296869567/2000000000) (1513052373/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2470102839/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3245225149/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (63833609/200000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1981925361/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1377/8192) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp167 rp168 h1 h2
  have hx28r : (190767042105221183371/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23851503358276780419/512000000000000000) := imul_nn (190767042105221183371/4096000000000000000) (23851503358276780419/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (679387/262144) (682277/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5319/2048) (1445/262144) (by norm_num) hx28
  have hc28r : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131393689/2500000000) := cos_encl2 _ (5319/2048) (isub (-1716560669/2000000000) (-2131393689/2500000000) (imul_py (-8554254031/10000000000) (-855412407/1000000000) pt166.1 hd28.1 (by norm_num)) (imul_px (-14274657/5000000000) (14274657/5000000000) pt166.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306603363/2500000000) := sin_encl2 _ (5319/2048) (iadd (5132028603/10000000000) (1306603363/2500000000) (imul_nn (1294795421/2500000000) (5179260371/10000000000) pt166.2 hd28.1 (by norm_num)) (imul_nx (-47153081/10000000000) (47153081/10000000000) pt166.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1716560669/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2131393689/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (5132028603/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1306603363/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1461594173/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-716535427/5000000000) := imul_px (-1461594173/10000000000) (-716535427/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (862646897/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (890023357/10000000000) := imul_nn (862646897/10000000000) (890023357/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (504254333/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (362430859/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4054327347/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4853874079/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-424723663/5000000000) (-9375979/200000000) hM hS28 (by norm_num)
  have e2 := imul_nn (56667044299/10000000000) (67858249851/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-10231159211/2500000000) (-5015747989/1250000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (14892960129/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (27263466989/10000000000) := iadd (14892960129/10000000000) (27263466989/10000000000) (iadd (55817596973/10000000000) (67389450901/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14095853729/10000000000) (25334324071/10000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-91010139/400000000) (-1884628727/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (6038528279/2500000000) (6230163499/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-447008577/500000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (345546443/1000000000) := isub (-447008577/500000000) (345546443/1000000000) (isub (1997560307/1250000000) (13804788773/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (666154029/10000000000) (685122269/10000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (6028577091/5000000000) (12442726439/10000000000) hT hi28 (by norm_num)
  have hY := iadd (12723308211/10000000000) (3281962177/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20433414827/10000000000) (-5007482291/2500000000) hT hr28 (by norm_num)
  have v2 := imul_py (-417198449/10000000000) (-200498009/5000000000) hM hi28 (by norm_num)
  have hYI := isub (-20032418809/10000000000) (-3922546143/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-61155479569/312500000) (-1956014844327/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2183895111/2500000000) (9829845429/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (280310786339/10000000000) (286030376273/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (94196517/1250000000) (874879203/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (11242574339/400000000) (71726313869/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1436724481/10000000000) (-312967643/2500000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-2177192209/125000000) (-84367506797/5000000000) hw hi28 (by norm_num)
  have hZI := isub (167298289113/10000000000) (43230876537/2500000000) g3 g4 (by norm_num)
  have hPR2 : (9165536841/10000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (21755697573/10000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1364105391/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (1748290891/1250000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9165536841/10000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1364105391/10000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (17/32) (137/256) (57263/4096) (357131/2097152) (9165536841/10000000000) (1364105391/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp169 rp170 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt63.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt63.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1666780641/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-664476549/1000000000) := imul_px (-1666780641/2500000000) (-664476549/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-449229477/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-887977943/5000000000) := imul_px (-449229477/2500000000) (-887977943/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (833219359/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (335523451/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-449229477/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-887977943/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp171 rp172 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt66.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt66.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt66.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt66.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2606510729/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5183479533/10000000000) := imul_px (-2606510729/5000000000) (-5183479533/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (191009487/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1937868367/10000000000) := imul_nn (191009487/1000000000) (1937868367/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-940072011/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1828245023/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (56588481/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (161912481/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp173 rp174 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt69.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt69.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt69.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt69.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4094230239/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3302353/8000000) := imul_nn (4094230239/10000000000) (3302353/8000000) hp4 hc4 (by norm_num)
  have hi4 : (1180849311/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (598588009/2500000000) := imul_nn (1180849311/5000000000) (598588009/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2214086217/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2299696227/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (38669931/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2556264517/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp175 rp176 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt72.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3712596513/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-114929233/312500000) := imul_px (-3712596513/10000000000) (-114929233/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-1020200681/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-250807963/1250000000) := imul_px (-1020200681/5000000000) (-250807963/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-187313787/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1378039229/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (217237111/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (549800813/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp177 rp178 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1894611699/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1909020013/5000000000) := imul_nn (1894611699/5000000000) (1909020013/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-364969307/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-339012787/10000000000) := imul_px (-364969307/10000000000) (-339012787/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1145356551/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2440000797/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (13900983/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (105394013/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp179 rp180 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-837652149/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1642081977/10000000000) := imul_px (-837652149/5000000000) (-1642081977/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (24666333/80000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (779475391/2500000000) := imul_nn (24666333/80000000) (779475391/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (153852201/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (39895941/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (157639827/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (332868959/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp181 rp182 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt81.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-582325799/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2293759721/10000000000) := imul_px (-582325799/2500000000) (-2293759721/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-467001499/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2299458881/10000000000) := imul_px (-467001499/2000000000) (-2299458881/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-214236799/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1495840901/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (163557809/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1029230709/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp183 rp184 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt84.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt84.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt84.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt84.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2314524281/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2349574541/10000000000) := imul_nn (2314524281/10000000000) (2349574541/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-201763183/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-396588199/2000000000) := imul_px (-201763183/1000000000) (-396588199/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (600629889/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (21343341/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-239968557/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-476855143/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp185 rp186 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt87.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt87.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt87.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt87.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (52017003/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (338477/1600000) := imul_nn (52017003/250000000) (338477/1600000) hp10 hc10 (by norm_num)
  have hi10 : (1989527447/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (506057649/2500000000) := imul_nn (1989527447/10000000000) (506057649/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2681310009/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (296921489/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (394842331/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (107052031/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp187 rp188 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1397425649/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1365006213/10000000000) := imul_px (-1397425649/10000000000) (-1365006213/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (37045881/156250000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (96183439/400000000) := imul_nn (37045881/156250000) (96183439/400000000) hp11 hs11 (by norm_num)
  have hS11 : (32097109/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1604208677/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1580310523/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (695021257/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt93.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt93.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt93.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt93.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2609081797/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1290029483/5000000000) := imul_px (-2609081797/10000000000) (-1290029483/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-458513567/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-431972749/10000000000) := imul_px (-458513567/10000000000) (-431972749/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1325197437/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-975850289/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2702107479/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (95097923/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp191 rp192 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt96.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt96.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt96.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt96.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-716592733/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-86001589/1250000000) := imul_px (-716592733/10000000000) (-86001589/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1218616129/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2406694773/10000000000) := imul_px (-1218616129/5000000000) (-2406694773/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-204179017/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1663863001/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (264875221/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (636438763/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp193 rp194 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt99.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt99.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt99.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt99.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1641365653/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1674498101/10000000000) := imul_nn (1641365653/10000000000) (1674498101/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1784098019/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1750828171/10000000000) := imul_px (-1784098019/10000000000) (-1750828171/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-400424517/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (106351/100000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-759611399/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-34824669/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp195 rp196 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt102.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt102.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt102.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt102.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (459266697/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1161979381/5000000000) := imul_nn (459266697/2000000000) (1161979381/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (164190371/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2761043/78125000) := imul_nn (164190371/5000000000) (2761043/78125000) hp15 hs15 (by norm_num)
  have hS15 : (236988621/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1167296931/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-148855257/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-23780497/312500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp197 rp198 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt105.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt105.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt105.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt105.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (221832229/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1140155089/10000000000) := imul_nn (221832229/2000000000) (1140155089/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (969627417/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1971268981/10000000000) := imul_nn (969627417/5000000000) (1971268981/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3005070113/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3474748951/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (374206389/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1210293077/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp199 rp200 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt108.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt108.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt108.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt108.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-711479829/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-341883689/5000000000) := imul_px (-711479829/10000000000) (-341883689/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (410815679/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2083740163/10000000000) := imul_nn (410815679/2000000000) (2083740163/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (573397571/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2790981573/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2802491173/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (82350831/250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp201 rp202 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt111.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt111.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt111.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt111.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1924840403/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-378840949/2000000000) := imul_px (-1924840403/10000000000) (-378840949/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (225057647/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (232365771/2500000000) := imul_nn (225057647/2500000000) (232365771/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (368749881/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (224194207/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3702721761/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1055874081/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp203 rp204 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt114.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt114.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt114.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt114.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1973923249/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1945218133/10000000000) := imul_px (-1973923249/10000000000) (-1945218133/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-637964667/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-611508039/10000000000) := imul_px (-637964667/10000000000) (-611508039/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-200646671/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-209688261/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1532378547/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (722397657/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp205 rp206 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt117.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt117.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt117.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt117.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-105269699/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-40931609/400000000) := imul_px (-105269699/1000000000) (-40931609/400000000) hp20 hc20 (by norm_num)
  have hi20 : (-107864531/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-847663471/5000000000) := imul_px (-107864531/625000000) (-847663471/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1328935179/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-207173153/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (669462299/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1916661343/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp207 rp208 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt120.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt120.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt120.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt120.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (254111637/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (277350593/10000000000) := imul_nn (254111637/10000000000) (277350593/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-971884221/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-479503513/2500000000) := imul_px (-971884221/5000000000) (-479503513/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2403758721/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1794380937/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-151210961/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-1352709/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp209 rp210 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt123.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt123.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt123.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt123.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (665422311/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (680475151/5000000000) := imul_nn (665422311/5000000000) (680475151/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1357623803/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1327524051/10000000000) := imul_px (-1357623803/10000000000) (-1327524051/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1072914099/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-86686127/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1962467647/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-33221919/250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp211 rp212 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt126.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt126.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt126.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt126.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (56833449/312500000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1844361221/10000000000) := imul_nn (56833449/312500000) (1844361221/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-313058367/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-289733723/10000000000) := imul_px (-313058367/10000000000) (-289733723/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (745756269/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (705465293/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1137763007/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1618610483/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3062609/16777216) := rpow_mid 24 (by norm_num) rp213 rp214 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt129.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt129.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt129.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt129.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (408260583/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1661839273/10000000000) := imul_nn (408260583/2500000000) (1661839273/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (373051813/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (154716937/2000000000) := imul_nn (373051813/5000000000) (154716937/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (2378798601/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3072769859/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-382355597/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-422512899/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2996429/16777216) := rpow_mid 25 (by norm_num) rp215 rp216 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt132.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt132.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt132.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt132.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (470663583/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (9693741/100000000) := imul_nn (470663583/5000000000) (9693741/100000000) hp25 hc25 (by norm_num)
  have hi25 : (1481312413/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1510375481/10000000000) := imul_nn (1481312413/10000000000) (1510375481/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3320125767/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4042143959/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-1924399/400000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (665349683/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2934191/16777216) := rpow_mid 26 (by norm_num) rp217 rp218 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373048795507024602119/8192000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (373048795507024602119/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619725/1048576) (1631475/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3175/2048) (5875/1048576) (by norm_num) hx26
  have hc26r : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (130517903/5000000000) := cos_encl2 _ (3175/2048) (isub (148999407/10000000000) (130517903/5000000000) (imul_nn (205015997/10000000000) (12813701/625000000) pt135.1 hd26.1 (by norm_num)) (imul_px (-5601659/1000000000) (5601659/1000000000) pt135.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999523413/5000000000) := sin_encl2 _ (3175/2048) (iadd (9996592519/10000000000) (4999523413/5000000000) (imul_nn (9997741209/10000000000) (1249737267/1250000000) pt135.2 hd26.1 (by norm_num)) (imul_px (-114869/1000000000) (114869/1000000000) pt135.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (130517903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4999523413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (25729131/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (45652921/10000000000) := imul_nn (25729131/10000000000) (45652921/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1726205841/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1748747421/10000000000) := imul_nn (1726205841/10000000000) (1748747421/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (1672927449/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (51097461/125000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (839047933/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (150881069/625000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1900186831/10000000000) (-192778749/1250000000) hM hS26 (by norm_num)
  have e2 := imul_nn (4689819091/2000000000) (8435415781/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (334478703/5000000000) (593487973/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (2221786603/1000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (16693204539/5000000000) := iadd (2221786603/1000000000) (16693204539/5000000000) (iadd (1346806789/625000000) (8049858283/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11688436947/2500000000) (57134845577/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1122177951/10000000000) (-773497313/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (22440675933/5000000000) (22733716473/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (411962431/2000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (6687835831/5000000000) := isub (411962431/2000000000) (6687835831/5000000000) (isub (47527245101/10000000000) (7282127941/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-848859/400000000) (-11859521/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (1206068329/500000000) (24442118037/10000000000) hT hi26 (by norm_num)
  have hY := iadd (4820029021/2000000000) (6107564629/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (359529429/10000000000) (638087623/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-812894309/10000000000) (-198918251/2500000000) hM hi26 (by norm_num)
  have hYI := isub (1155202433/10000000000) (362745483/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956051160247/10000000000) (-244386359453/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (9825210571/10000000000) (2729868889/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-892994491/1000000000) (-201211157/400000000) hw hr26 (by norm_num)
  have g2 := imul_nn (1696033587/10000000000) (238692559/1250000000) hwi hi26 (by norm_num)
  have hZ := iadd (-7233911323/10000000000) (-3120738453/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6319853/2500000000) (12462649/2500000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-342063942183/10000000000) (-168744464459/5000000000) hw hi26 (by norm_num)
  have hZI := isub (33751420833/1000000000) (342113792779/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4989775579/5000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (266579177/125000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2416097497/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (13894589013/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4989775579/5000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2416097497/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (137/256) (69/128) (114499/8192) (2934191/16777216) (4989775579/5000000000) (2416097497/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp169 rp170 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt138.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt138.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt138.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt138.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-832879679/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6640087651/10000000000) := imul_px (-832879679/1250000000) (-6640087651/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-907110421/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-223893053/1250000000) := imul_px (-907110421/5000000000) (-223893053/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (417120321/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3359912349/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-907110421/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-223893053/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp171 rp172 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt139.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt139.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt139.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt139.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5219689831/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2594951103/5000000000) := imul_px (-5219689831/10000000000) (-2594951103/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (945977769/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (60014121/312500000) := imul_nn (945977769/5000000000) (60014121/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-1882727263/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1829989857/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9716837/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (16163431/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp173 rp174 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt140.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt140.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt140.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt140.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4083865121/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (411732671/1000000000) := imul_nn (4083865121/10000000000) (411732671/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (2379956327/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1206089823/5000000000) := imul_nn (2379956327/10000000000) (1206089823/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1100568929/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2287336853/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2457691023/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1270743547/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp175 rp176 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt141.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt141.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt141.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt141.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3701561263/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1833464337/5000000000) := imul_px (-3701561263/10000000000) (-1833464337/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2060003247/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2026495867/10000000000) := imul_px (-2060003247/10000000000) (-2026495867/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-300084681/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1379591821/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (12427743/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (514991227/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp177 rp178 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt142.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt142.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt142.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt142.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (18956489/50000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1909979691/5000000000) := imul_nn (18956489/50000000) (1909979691/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-342426163/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-9905287/312500000) := imul_px (-342426163/10000000000) (-9905287/312500000) hp6 hs6 (by norm_num)
  have hS6 : (458174879/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2440367561/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (55261613/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (198022043/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp179 rp180 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt143.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt143.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt143.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt143.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-847393723/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1661893059/10000000000) := imul_px (-847393723/5000000000) (-1661893059/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3072786601/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (310722499/1000000000) := imul_nn (3072786601/10000000000) (310722499/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (596086949/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (389237251/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1564024107/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3305247033/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp181 rp182 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt144.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt144.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt144.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt144.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2313361409/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2277913559/10000000000) := imul_px (-2313361409/10000000000) (-2277913559/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2350721247/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1157619231/5000000000) := imul_px (-2350721247/10000000000) (-1157619231/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-85863723/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1499439057/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (777326967/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (990008571/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp183 rp184 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt145.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt145.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt145.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt145.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (36389823/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (472865087/2000000000) := imul_nn (36389823/156250000) (472865087/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1000337529/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-982815941/5000000000) := imul_px (-1000337529/5000000000) (-982815941/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (152918553/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (432443189/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1223348091/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-975623311/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp185 rp186 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt146.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt146.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt146.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt146.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1032579143/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (524879491/2500000000) := imul_nn (1032579143/5000000000) (524879491/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (2006065903/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2040349559/10000000000) := imul_nn (2006065903/10000000000) (2040349559/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1338416249/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1482202171/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (195679453/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (133090781/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp187 rp188 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt147.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt147.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt147.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt147.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1416296597/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-55334401/400000000) := imul_px (-1416296597/10000000000) (-55334401/400000000) hp11 hc11 (by norm_num)
  have hi11 : (1179960763/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1196937773/5000000000) := imul_nn (1179960763/5000000000) (1196937773/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1260535901/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1581044317/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1571319669/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1729300897/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt148.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt148.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt148.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt148.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-651400513/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2576425077/10000000000) := imul_px (-651400513/2500000000) (-2576425077/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-95779021/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-452103871/10000000000) := imul_px (-95779021/2000000000) (-452103871/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1345066151/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-24884519/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2663744233/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3006497923/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp191 rp192 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt149.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt149.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt149.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt149.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-348007409/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-668331559/10000000000) := imul_px (-348007409/5000000000) (-668331559/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2442811583/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2412606537/10000000000) := imul_px (-2442811583/10000000000) (-2412606537/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2041080969/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1663712319/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4418653/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (296945693/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp193 rp194 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt150.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt150.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt150.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt150.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (413973611/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1689196531/10000000000) := imul_nn (413973611/2500000000) (1689196531/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-885169849/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-868471259/5000000000) := imul_px (-885169849/5000000000) (-868471259/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-15407461/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6371053/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-193675881/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-285762783/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp195 rp196 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt151.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt151.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt151.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt151.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1146492071/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2320786111/10000000000) := imul_nn (1146492071/5000000000) (2320786111/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (43707491/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (374968481/10000000000) := imul_nn (43707491/1250000000) (374968481/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1907797617/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2346270323/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-14996839/125000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-768082651/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp197 rp198 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt152.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt152.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt152.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt152.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (68262869/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (224530647/2000000000) := imul_nn (68262869/625000000) (224530647/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (974610397/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (61903719/312500000) := imul_nn (974610397/5000000000) (61903719/312500000) hp16 hs16 (by norm_num)
  have hS16 : (3000003521/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1734461779/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (374736837/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1212836357/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp199 rp200 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt153.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt153.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt153.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt153.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-730593061/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-35148983/500000000) := imul_px (-730593061/10000000000) (-35148983/500000000) hp17 hc17 (by norm_num)
  have hi17 : (2047505599/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (415438611/2000000000) := imul_nn (2047505599/10000000000) (415438611/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (113470523/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1382971949/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2796979273/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (822507353/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp201 rp202 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt154.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt154.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt154.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt154.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-241638581/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1902744541/10000000000) := imul_px (-241638581/1250000000) (-1902744541/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (220684441/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (4557231/50000000) := imul_nn (220684441/2500000000) (4557231/50000000) hp18 hs18 (by norm_num)
  have hS18 : (84075453/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (863199357/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3679717037/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1050368903/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp203 rp204 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt155.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt155.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt155.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt155.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-393550991/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1939000133/10000000000) := imul_px (-393550991/2000000000) (-1939000133/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-328524523/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-630634651/10000000000) := imul_px (-328524523/5000000000) (-630634651/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1631453143/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-134475097/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3022667991/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3570840961/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp205 rp206 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt156.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt156.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt156.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt156.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-32377579/312500000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-251599819/2500000000) := imul_px (-32377579/312500000) (-251599819/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-867985787/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-17052961/100000000) := imul_px (-867985787/5000000000) (-17052961/100000000) hp20 hs20 (by norm_num)
  have hS20 : (-2667535671/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-520550013/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1286696417/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1865544861/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp207 rp208 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt157.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt157.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt157.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt157.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (34126517/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (296134811/10000000000) := imul_nn (34126517/1250000000) (296134811/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-194114131/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1915269923/10000000000) := imul_px (-194114131/1000000000) (-1915269923/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-478904707/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1786065241/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-654444893/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-24862531/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp209 rp210 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt158.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt158.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt158.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt158.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1344579993/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1374604119/10000000000) := imul_nn (1344579993/10000000000) (1374604119/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-67184343/500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-16421503/125000000) := imul_px (-67184343/500000000) (-16421503/125000000) hp22 hs22 (by norm_num)
  have hS22 : (-524971771/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-205730561/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1998131753/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-681722651/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp211 rp212 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt159.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt159.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt159.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt159.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (910938131/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1847416337/10000000000) := imul_nn (910938131/5000000000) (1847416337/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-293333531/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-27007679/1000000000) := imul_px (-293333531/10000000000) (-27007679/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (9649159/125000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (287191043/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-572866321/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-408380523/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3062609/16777216) := rpow_mid 24 (by norm_num) rp213 rp214 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt160.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt160.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt160.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt160.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (325058861/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (330766743/2000000000) := imul_nn (325058861/2000000000) (330766743/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (381626899/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (395067403/5000000000) := imul_nn (381626899/5000000000) (395067403/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (95889081/400000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (308978893/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-764105743/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-421693643/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2996429/16777216) := rpow_mid 25 (by norm_num) rp215 rp216 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt161.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt161.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt161.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt161.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (92505093/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (38136267/400000000) := imul_nn (92505093/1000000000) (38136267/400000000) hp25 hc25 (by norm_num)
  have hi25 : (745691989/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1520654351/10000000000) := imul_nn (745691989/5000000000) (1520654351/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (664455591/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (808639121/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-9206877/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (135453413/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2934191/16777216) := rpow_mid 26 (by norm_num) rp217 rp218 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt162.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt162.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt162.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt162.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (3593551/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (26862921/10000000000) := imul_nn (3593551/5000000000) (26862921/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (86329527/500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1748926387/10000000000) := imul_nn (86329527/500000000) (1748926387/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3329465057/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2035029263/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (211220379/1250000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (606548363/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (718881/4194304) := rpow_mid 27 (by norm_num) rp219 rp220 h1 h2
  have hx27r : (47171253165065183077/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188729506458057428227/4096000000000000000) := imul_nn (47171253165065183077/1024000000000000000) (188729506458057428227/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (17067/8192) (17157/8192) hx27r (by norm_num)
  have hd27 := dtrig _ (2139/1024) (45/8192) (by norm_num) hx27
  have hc27r : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490425269/1000000000) := cos_encl2 _ (2139/1024) (isub (-4999774001/10000000000) (-490425269/1000000000) (imul_py (-4952050703/10000000000) (-1237993997/2500000000) pt163.1 hd27.1 (by norm_num)) (imul_px (-23861649/5000000000) (23861649/5000000000) pt163.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (435748179/500000000) := sin_encl2 _ (2139/1024) (iadd (8660427649/10000000000) (435748179/500000000) (imul_nn (2171907519/2500000000) (8687761153/10000000000) pt163.2 hd27.1 (by norm_num)) (imul_nx (-27202427/10000000000) (27202427/10000000000) pt163.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-4999774001/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-490425269/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8660427649/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (435748179/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-428467099/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-103726079/1250000000) := imul_px (-428467099/5000000000) (-103726079/1250000000) hp27 hc27 (by norm_num)
  have hi27 : (1465360387/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (74684879/500000000) := imul_nn (1465360387/10000000000) (74684879/500000000) hp27 hs27 (by norm_num)
  have hS27 : (2472530859/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1620124947/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3155123419/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (489986379/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-188276239/1250000000) (-71230137/625000000) hM hS27 (by norm_num)
  have e2 := imul_nn (44098935101/10000000000) (3425059817/625000000) hT hI27 (by norm_num)
  have e3 := icmul (-11568611673/5000000000) (-2800604133/1250000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (19455501843/10000000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (3907055227/1250000000) := iadd (19455501843/10000000000) (3907055227/1250000000) (iadd (42592725189/10000000000) (41922871/7812500) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (34558387551/10000000000) (45299421309/10000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-1822136847/10000000000) (-14543147/100000000) hM hI27 (by norm_num)
  have f3 := icmul (39564730449/10000000000) (2016491733/500000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-4317132409/10000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (7556827707/10000000000) := isub (-4317132409/10000000000) (7556827707/10000000000) (isub (36012702251/10000000000) (11780389539/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (95622479/2500000000) (398340507/10000000000) hM hr27 (by norm_num)
  have u2 := imul_nn (640038677/312500000) (20882227667/10000000000) hT hi27 (by norm_num)
  have hY := iadd (1043186379/500000000) (10640284087/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2995033141/2500000000) (-11598176093/10000000000) hT hr27 (by norm_num)
  have v2 := imul_py (-138867197/2000000000) (-675439553/10000000000) hM hi27 (by norm_num)
  have hYI := isub (-11304693011/10000000000) (-2725960027/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978486299813/5000000000) (-391202419549/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9827527999/10000000000) (10922050477/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1623115723/100000000) (167699674517/10000000000) hw hr27 (by norm_num)
  have g2 := imul_nn (1440087023/10000000000) (1631424037/10000000000) hwi hi27 (by norm_num)
  have hZ := iadd (163751659323/10000000000) (84665549277/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-935947857/10000000000) (-203874189/2500000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-292312523619/10000000000) (-71656566113/2500000000) hw hi27 (by norm_num)
  have hZI := isub (57138063319/2000000000) (291497026863/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9320624111/10000000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (10673602437/5000000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2016547881/10000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (2821771279/2000000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9320624111/10000000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2016547881/10000000000)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 27 σ t (137/256) (69/128) (57263/4096) (718881/4194304) (9320624111/10000000000) (2016547881/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp64 rp65 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt221.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt221.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt221.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt221.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6677360407/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-207960861/312500000) := imul_px (-6677360407/10000000000) (-207960861/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-915699447/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-361957181/2000000000) := imul_px (-915699447/5000000000) (-361957181/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3322639593/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (104539139/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-915699447/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-361957181/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp67 rp68 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt222.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt222.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt222.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt222.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5249568757/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5219668033/10000000000) := imul_px (-5249568757/10000000000) (-5219668033/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (375928717/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1908293721/10000000000) := imul_nn (375928717/2000000000) (1908293721/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-481732291/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-374883117/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (48244691/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (12313477/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt223.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt223.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt223.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt223.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2047487893/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4129495667/10000000000) := imul_nn (2047487893/5000000000) (4129495667/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (24102329/100000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (61102899/250000000) := imul_nn (24102329/100000000) (61102899/250000000) hp4 hs4 (by norm_num)
  have hS4 : (1084023311/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1127540041/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2458477591/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (79456993/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt224.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt224.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt224.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt224.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-371369087/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-735815139/2000000000) := imul_px (-371369087/1000000000) (-735815139/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1046331111/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2059374323/10000000000) := imul_px (-1046331111/5000000000) (-2059374323/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-193205531/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1423995613/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (365815369/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (483249453/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp76 rp77 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt225.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt225.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt225.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt225.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (763976413/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (962148147/2500000000) := imul_nn (763976413/2000000000) (962148147/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-322121411/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-18561413/625000000) := imul_px (-322121411/10000000000) (-18561413/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2274237817/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (96983879/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21846979/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (37253369/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt226.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt226.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt226.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt226.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1727411087/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1694340013/10000000000) := imul_px (-1727411087/10000000000) (-1694340013/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (385681863/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1560058621/5000000000) := imul_nn (385681863/1250000000) (1560058621/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (54682673/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (365128481/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1564574431/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3306384087/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp82 rp83 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt227.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt227.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt227.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt227.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2316045603/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-456082367/2000000000) := imul_px (-2316045603/10000000000) (-456082367/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-596405819/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1174960959/5000000000) := imul_px (-596405819/2500000000) (-1174960959/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1769218873/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1550154873/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (371762793/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (956462169/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp85 rp86 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt228.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt228.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt228.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt228.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2362677051/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1199143521/5000000000) := imul_nn (2362677051/10000000000) (1199143521/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-250204799/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-196640513/1000000000) := imul_px (-250204799/1250000000) (-196640513/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (296729089/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (848132169/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-629056403/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1009942961/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp88 rp89 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt229.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt229.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt229.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt229.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (82740537/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (262972011/1250000000) := imul_nn (82740537/400000000) (262972011/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1019602607/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (207443883/1000000000) := imul_nn (1019602607/5000000000) (207443883/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2661971603/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2951908257/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (97636551/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1064495869/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp91 rp92 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt230.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt230.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt230.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt230.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-724739097/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-354064453/2500000000) := imul_px (-724739097/5000000000) (-354064453/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1185163127/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2404586101/10000000000) := imul_nn (1185163127/5000000000) (2404586101/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1212493409/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (307130089/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1575709331/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (346908197/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp94 rp95 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt231.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt231.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt231.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt231.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-164190321/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-649386493/2500000000) := imul_px (-164190321/625000000) (-649386493/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-505064699/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-478413813/10000000000) := imul_px (-505064699/10000000000) (-478413813/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1414551727/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1061895527/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2646353963/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2990668157/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt232.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt232.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt232.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt232.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-682647549/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-130936409/2000000000) := imul_px (-682647549/10000000000) (-130936409/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2473006883/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2442572353/10000000000) := imul_px (-2473006883/10000000000) (-2442572353/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-524299819/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-429144393/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4333677/250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (137023951/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp100 rp101 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt233.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt233.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt233.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt233.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (105544259/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (861028369/5000000000) := imul_nn (105544259/625000000) (861028369/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1773601283/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1740182869/10000000000) := imul_px (-1773601283/10000000000) (-1740182869/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-102122783/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2739583/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1600254203/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-238417413/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp103 rp104 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt234.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt234.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt234.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt234.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1157018601/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2342184229/10000000000) := imul_nn (1157018601/5000000000) (2342184229/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (187038871/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (199603191/5000000000) := imul_nn (187038871/5000000000) (199603191/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (190554607/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (469532679/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1226176461/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-792880683/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp106 rp107 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt235.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt235.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt235.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt235.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1085862587/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (558080081/5000000000) := imul_nn (1085862587/10000000000) (558080081/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1980880929/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1006326827/5000000000) := imul_nn (1980880929/10000000000) (1006326827/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2991408657/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3463823557/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (188676117/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1219772971/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt236.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt236.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt236.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt236.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-757984703/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-365084581/5000000000) := imul_px (-757984703/10000000000) (-365084581/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (515867753/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (418701099/2000000000) := imul_nn (515867753/2500000000) (418701099/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (1116711977/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (546730879/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (70454387/250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1656639233/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp112 rp113 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt237.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt237.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt237.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt237.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-981934093/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1933072239/10000000000) := imul_px (-981934093/5000000000) (-1933072239/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (873653807/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (112866769/1250000000) := imul_nn (873653807/10000000000) (112866769/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (33694471/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (200145539/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3691829287/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2108106309/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp115 rp116 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt238.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt238.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt238.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt238.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-396832551/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1954879299/10000000000) := imul_px (-396832551/2000000000) (-1954879299/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-684115259/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-656995469/10000000000) := imul_px (-684115259/10000000000) (-656995469/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1714606987/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1154297143/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (751928507/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3559217149/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp118 rp119 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt239.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt239.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt239.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt239.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-128783651/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1000445067/10000000000) := imul_px (-128783651/1250000000) (-1000445067/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-353369139/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1735932419/10000000000) := imul_px (-353369139/2000000000) (-1735932419/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-548975239/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-215474221/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1240868333/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (182328473/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp121 rp122 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt240.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt240.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt240.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt240.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (296104647/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (319837107/10000000000) := imul_nn (296104647/10000000000) (319837107/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1961404341/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-387007017/2000000000) := imul_px (-1961404341/10000000000) (-387007017/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-612192887/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1834905103/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-90067001/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-22350071/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt241.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt241.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt241.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt241.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (343632693/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (702559089/5000000000) := imul_nn (343632693/2500000000) (702559089/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-269181367/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-52616867/400000000) := imul_px (-269181367/2000000000) (-52616867/400000000) hp22 hs22 (by norm_num)
  have hS22 : (-134280097/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-17191477/400000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2066442843/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-142717203/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp127 rp128 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt242.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt242.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt242.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt242.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (92363031/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (234112613/1250000000) := imul_nn (92363031/500000000) (234112613/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-1110553/40000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-127298141/5000000000) := imul_px (-1110553/40000000) (-127298141/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (193254961/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1443113979/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2344081093/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-210221039/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp130 rp131 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt243.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt243.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt243.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt243.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (409311189/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (104159119/625000000) := imul_nn (409311189/2500000000) (104159119/625000000) hp24 hc24 (by norm_num)
  have hi24 : (789370837/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (817385003/10000000000) := imul_nn (789370837/10000000000) (817385003/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (12051323/50000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3109659883/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-97169391/625000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-864383309/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp133 rp134 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt244.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt244.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt244.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt244.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (92111017/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (189948381/2000000000) := imul_nn (92111017/1000000000) (189948381/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (94996793/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (774771981/5000000000) := imul_nn (94996793/625000000) (774771981/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (333137477/1000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1014850447/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-1086299/312500000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (685160653/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp136 rp137 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt245.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt245.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt245.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt245.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-5824279/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (8173207/10000000000) := imul_px (-5824279/5000000000) (8173207/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (437218331/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1771323611/10000000000) := imul_nn (437218331/2500000000) (1771323611/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (829931553/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (813514999/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (428527939/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (307060533/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2875519/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp164 rp165 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377548000511496997637/8192000000000000000) := imul_nn (23591188307243972249/512000000000000000) (377548000511496997637/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195827/1048576) (2207373/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1075/512) (5773/1048576) (by norm_num) hx27
  have hc27r : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997476907/10000000000) := cos_encl2 _ (1075/512) (isub (-509262413/1000000000) (-4997476907/10000000000) (imul_py (-4036071/8000000) (-5045012287/10000000000) pt246.1 hd27.1 (by norm_num)) (imul_px (-2376769/500000000) (2376769/500000000) pt246.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082730139/1250000000) := sin_encl2 _ (1075/512) (iadd (4303079079/5000000000) (1082730139/1250000000) (imul_nn (8633934207/10000000000) (8634065063/10000000000) pt246.2 hd27.1 (by norm_num)) (imul_nx (-27776049/10000000000) (27776049/10000000000) pt246.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4997476907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1082730139/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-884158259/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-428269499/5000000000) := imul_px (-884158259/10000000000) (-428269499/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (737523177/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (375957373/2500000000) := imul_nn (737523177/5000000000) (375957373/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (2435567953/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3211035997/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (318915811/1000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (990078439/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1377/8192) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp167 rp168 h1 h2
  have hx28r : (95406013433054267927/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47714252906775405189/1024000000000000000) := imul_nn (95406013433054267927/2048000000000000000) (47714252906775405189/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (682273/262144) (685279/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2671/1024) (1503/262144) (by norm_num) hx28
  have hc28r : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858259477/1000000000) := cos_encl2 _ (2671/1024) (isub (-432051073/500000000) (-858259477/1000000000) (imul_py (-861187889/1000000000) (-430586867/500000000) pt247.1 hd28.1 (by norm_num)) (imul_px (-2914257/1000000000) (2914257/1000000000) pt247.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (256612181/500000000) := sin_encl2 _ (2671/1024) (iadd (503340783/1000000000) (256612181/500000000) (imul_nn (317673997/625000000) (2541433749/5000000000) pt247.2 hd28.1 (by norm_num)) (imul_nx (-24688061/5000000000) (24688061/5000000000) pt247.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-858259477/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (256612181/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1471508329/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-288531079/2000000000) := imul_px (-1471508329/10000000000) (-288531079/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (846069651/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (873986863/10000000000) := imul_nn (846069651/10000000000) (873986863/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (120507453/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (884190301/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4035227761/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4834300619/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1383815/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp249 rp250 h1 h2
  have hx29r : (24102682639057661233/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3085870713700350147/65536000000000000) := imul_nn (24102682639057661233/512000000000000000) (3085870713700350147/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (405393/131072) (406895/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3173/1024) (751/131072) (by norm_num) hx29
  have hc29r : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988148981/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993234383/10000000000) (-9988148981/10000000000) (imul_py (-124884671/125000000) (-2497652421/2500000000) pt248.1 hd29.1 (by norm_num)) (imul_px (-2460703/10000000000) (2460703/10000000000) pt248.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (486710173/10000000000) := sin_encl2 _ (3173/1024) (iadd (186107671/5000000000) (486710173/10000000000) (imul_nn (13420601/312500000) (429466283/10000000000) pt248.2 hd29.1 (by norm_num)) (imul_nx (-5724389/1000000000) (5724389/1000000000) pt248.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9988148981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (486710173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1670350273/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1647681043/10000000000) := imul_px (-1670350273/10000000000) (-1647681043/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (61401983/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (5084543/625000000) := imul_nn (61401983/10000000000) (5084543/625000000) hp29 hs29 (by norm_num)
  have hS29 : (-706290649/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (120699559/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (256039359/625000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4915653307/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-56577919/10000000000) (165536871/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (28635901981/5000000000) (17184534707/2500000000) hT hI29 (by norm_num)
  have e3 := icmul (-48440157917/10000000000) (-47782750247/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (4387534063/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (21286462323/10000000000) := iadd (4387534063/5000000000) (21286462323/10000000000) (iadd (57215226043/10000000000) (6906921257/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-395057191/400000000) (1687804759/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-288026561/1250000000) (-476073183/2500000000) hM hI29 (by norm_num)
  have f3 := icmul (1780657507/10000000000) (147451747/625000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-2066272999/2000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (110567987/500000000) := isub (-2066272999/2000000000) (110567987/500000000) (isub (-7972137043/10000000000) (3992017247/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (382957117/5000000000) (782976691/10000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (858413513/10000000000) (568798491/5000000000) hT hi29 (by norm_num)
  have hY := iadd (1624327747/10000000000) (1920573673/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11678688649/5000000000) (-4606990213/2000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-38134073/10000000000) (-3567791/1250000000) hM hi29 (by norm_num)
  have hYI := isub (-2332883497/1000000000) (-718650531/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1957897002847/10000000000) (-978468141853/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (436882019/500000000) (4916081429/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (161220340851/5000000000) (163518689661/5000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (13412711/2500000000) (9998411/1250000000) hwi hi29 (by norm_num)
  have hZ := iadd (161247166273/5000000000) (32711736661/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-205289449/1250000000) (-1439684441/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-15928018401/10000000000) (-6007988421/5000000000) hw hi29 (by norm_num)
  have hZI := isub (8298929/8000000) (362208349/250000000) g3 g4 (by norm_num)
  have hPR2 : (8741489141/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (21414290883/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (149606609/1250000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (13917410369/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8741489141/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (149606609/1250000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (17/32) (137/256) (114553/8192) (350535/2097152) (8741489141/10000000000) (149606609/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp64 rp65 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt251.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt251.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt251.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt251.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3336401551/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1330075163/2000000000) := imul_px (-3336401551/5000000000) (-1330075163/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-923648187/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-456606421/2500000000) := imul_px (-923648187/5000000000) (-456606421/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1663598449/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (669924837/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-923648187/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-456606421/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp67 rp68 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt252.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt252.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt252.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt252.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5255819957/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5226302583/10000000000) := imul_px (-5255819957/10000000000) (-5226302583/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1862240799/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1889889321/10000000000) := imul_nn (1862240799/10000000000) (1889889321/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1928623059/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-938339199/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (597777/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (63463637/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp70 rp71 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt253.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt253.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt253.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt253.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (816685789/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4117241739/10000000000) := imul_nn (816685789/2000000000) (4117241739/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (60771991/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2463566959/10000000000) := imul_nn (60771991/250000000) (2463566959/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1077402943/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2240563341/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (489164813/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (631757649/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt254.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt254.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt254.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt254.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-462795763/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3667993421/10000000000) := imul_px (-462795763/1250000000) (-3667993421/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-211227053/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-259926453/1250000000) := imul_px (-211227053/1000000000) (-259926453/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-773780109/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-4460719/31250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (66710707/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (111904743/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp76 rp77 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt255.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt255.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt255.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt255.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3821700383/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3850269537/10000000000) := imul_nn (3821700383/10000000000) (3850269537/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-299451749/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-274708663/10000000000) := imul_px (-299451749/10000000000) (-274708663/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (454828033/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2422839457/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (17050893/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (172910309/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp79 rp80 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt256.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt256.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt256.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt256.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1747315349/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1713758033/10000000000) := imul_px (-1747315349/10000000000) (-1713758033/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (960749/3125000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (621866309/2000000000) := imul_nn (960749/3125000) (621866309/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (32926551/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (44317589/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1554249293/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1641120927/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp82 rp83 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt257.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt257.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt257.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt257.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2299755479/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-452844729/2000000000) := imul_px (-2299755479/10000000000) (-452844729/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2401244091/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2365610193/10000000000) := imul_px (-2401244091/10000000000) (-2365610193/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1772930663/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1555142221/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (141450899/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (916631661/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp85 rp86 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt258.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt258.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt258.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt258.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (594327477/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2412587257/10000000000) := imul_nn (594327477/2500000000) (2412587257/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-991966761/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-487283353/2500000000) := imul_px (-991966761/5000000000) (-487283353/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (120875849/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (214361259/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1276679027/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1032501751/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp88 rp89 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt259.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt259.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt259.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt259.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (16422243/80000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2087243469/10000000000) := imul_nn (16422243/80000000) (2087243469/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (205582189/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2090289147/10000000000) := imul_nn (205582189/1000000000) (2090289147/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (132857981/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (588937701/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (779142863/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (264446849/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp91 rp92 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt260.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt260.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt260.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt260.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1467910107/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-717519859/5000000000) := imul_px (-1467910107/10000000000) (-717519859/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1179583713/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2393211971/10000000000) := imul_nn (1179583713/5000000000) (2393211971/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1189249513/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1509648787/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3138310289/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3450999367/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp94 rp95 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt261.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt261.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt261.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt261.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2622912717/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1296668487/5000000000) := imul_px (-2622912717/10000000000) (-1296668487/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-65832097/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-250076887/5000000000) := imul_px (-65832097/1250000000) (-250076887/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-358415801/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1083688187/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2611653513/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2950845593/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt262.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt262.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt262.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt262.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-330653923/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-6327711/100000000) := imul_px (-330653923/5000000000) (-6327711/100000000) hp13 hc13 (by norm_num)
  have hi13 : (-1239410347/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-244831989/1000000000) := imul_px (-1239410347/5000000000) (-244831989/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-41899421/200000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1716459287/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (132832819/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (502525703/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp100 rp101 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt263.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt263.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt263.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt263.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (34084573/200000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (434321161/2500000000) := imul_nn (34084573/200000000) (434321161/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-351676029/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1725291769/10000000000) := imul_px (-351676029/2000000000) (-1725291769/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-122107/3125000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (20825357/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-812773663/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-611383033/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp103 rp104 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt264.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt264.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt264.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt264.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2310459543/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1169393701/5000000000) := imul_nn (2310459543/10000000000) (1169393701/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (394339093/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (104959761/2500000000) := imul_nn (394339093/10000000000) (104959761/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1919717143/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2359612759/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1231208233/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-401463511/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp106 rp107 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt265.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt265.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt265.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt265.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (53353339/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (109781569/1000000000) := imul_nn (53353339/500000000) (109781569/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (497721921/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (25286277/125000000) := imul_nn (497721921/2500000000) (25286277/125000000) hp16 hs16 (by norm_num)
  have hS16 : (2986783923/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3457428449/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (759679451/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (609987569/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp109 rp110 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt266.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt266.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt266.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt266.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-388649343/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-749355473/10000000000) := imul_px (-388649343/5000000000) (-749355473/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1028215687/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2086562339/10000000000) := imul_nn (1028215687/5000000000) (2086562339/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2209485237/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (169254561/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (112644433/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3306537477/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp112 rp113 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt267.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt267.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt267.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt267.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-985952889/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-485336671/2500000000) := imul_px (-985952889/5000000000) (-485336671/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (427884567/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (884589019/10000000000) := imul_nn (427884567/5000000000) (884589019/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (237579459/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (191681573/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3671879959/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (130972703/312500000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp115 rp116 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt268.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt268.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt268.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt268.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1977620303/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1948139421/10000000000) := imul_px (-1977620303/10000000000) (-1948139421/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-703514549/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-135199851/2000000000) := imul_px (-703514549/10000000000) (-135199851/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-435010211/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1181413129/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (296836541/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3515127241/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp118 rp119 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt269.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt269.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt269.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt269.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1012877187/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-983533491/10000000000) := imul_px (-1012877187/10000000000) (-983533491/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-177653821/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1745901407/10000000000) := imul_px (-177653821/1000000000) (-1745901407/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2752918031/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-108247331/500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (186223/1562500) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (884612917/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp121 rp122 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt270.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt270.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt270.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt270.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (314984619/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (13559133/400000000) := imul_nn (314984619/10000000000) (13559133/400000000) hp21 hc21 (by norm_num)
  have hi21 : (-1958390221/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-77274027/400000000) := imul_px (-1958390221/10000000000) (-77274027/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-609483353/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-365193659/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-766563021/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-162624841/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp124 rp125 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt271.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt271.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt271.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt271.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1388006667/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (709391737/5000000000) := imul_nn (1388006667/10000000000) (709391737/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-2663327/20000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-260205143/2000000000) := imul_px (-2663327/20000000) (-260205143/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-209985349/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-407184821/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2098226521/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-365912639/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp127 rp128 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt272.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt272.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt272.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt272.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (924998163/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (468856269/2500000000) := imul_nn (924998163/5000000000) (468856269/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-258296707/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-235762937/10000000000) := imul_px (-258296707/10000000000) (-235762937/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (800069581/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (293648051/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-589130807/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1699413493/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp130 rp131 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt273.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt273.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt273.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt273.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (325721483/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1657735071/10000000000) := imul_nn (325721483/2000000000) (1657735071/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (50453889/625000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (834886493/10000000000) := imul_nn (50453889/625000000) (834886493/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (607169249/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1562987663/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-387315251/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-864527/10000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp133 rp134 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt274.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt274.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt274.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt274.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (904825711/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (466472723/5000000000) := imul_nn (904825711/10000000000) (466472723/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (765029239/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (779675511/5000000000) := imul_nn (765029239/5000000000) (779675511/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3333502707/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1014730193/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-9601263/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (347412011/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp136 rp137 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt275.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt275.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt275.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt275.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-6133689/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-85791/80000000) := imul_px (-6133689/2000000000) (-85791/80000000) hp26 hc26 (by norm_num)
  have hi26 : (174864899/1000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1771309129/10000000000) := imul_nn (174864899/1000000000) (1771309129/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (1651417131/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4048196897/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (27022601/156250000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2466133151/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2875519/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp164 rp165 h1 h2
  have hx27r : (47193500063910705919/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (47193500063910705919/1024000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2206965/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2161/1024) (5899/1048576) (by norm_num) hx27
  have hc27r : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5089198137/10000000000) := cos_encl2 _ (2161/1024) (isub (-5185809817/10000000000) (-5089198137/10000000000) (imul_py (-5137544627/10000000000) (-5137463327/10000000000) pt276.1 hd27.1 (by norm_num)) (imul_px (-4826519/1000000000) (4826519/1000000000) pt276.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (67252149/78125000) := sin_encl2 _ (2161/1024) (iadd (8550334481/10000000000) (67252149/78125000) (imul_nn (4289618447/5000000000) (8579372659/10000000000) pt276.2 hd27.1 (by norm_num)) (imul_nx (-28902413/10000000000) (28902413/10000000000) pt276.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5089198137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (67252149/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-180067347/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-872259493/10000000000) := imul_px (-180067347/2000000000) (-872259493/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (293095699/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1494529599/10000000000) := imul_nn (293095699/2000000000) (1494529599/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2402497527/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (793984351/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3194924959/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (15842651/40000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1377/8192) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp167 rp168 h1 h2
  have hx28r : (190857011626995888337/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (190857011626995888337/4096000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (685149/262144) (688035/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1341/512) (1443/262144) (by norm_num) hx28
  have hc28r : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159595607/2500000000) := cos_encl2 _ (1341/512) (isub (-4346725217/5000000000) (-2159595607/2500000000) (imul_py (-4332991039/5000000000) (-270807837/312500000) pt277.1 hd28.1 (by norm_num)) (imul_px (-6867089/2500000000) (6867089/2500000000) pt277.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5037768431/10000000000) := sin_encl2 _ (1341/512) (iadd (1235571789/2500000000) (5037768431/10000000000) (imul_nn (623748749/1250000000) (998013119/2000000000) pt277.2 hd28.1 (by norm_num)) (imul_nx (-11925709/2500000000) (11925709/2500000000) pt277.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2159595607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5037768431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-740218317/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-363008197/2500000000) := imul_px (-740218317/5000000000) (-363008197/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (415376551/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (6702331/78125000) := imul_nn (415376551/5000000000) (6702331/78125000) hp28 hs28 (by norm_num)
  have hS28 : (922060893/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (215488077/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4025678061/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2409280559/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1383815/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp249 rp250 h1 h2
  have hx29r : (48216729901541523623/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (154329902479981371/3276800000000000) := imul_nn (48216729901541523623/1024000000000000000) (154329902479981371/3276800000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1627529/524288) (1633399/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6369/2048) (2935/524288) (by norm_num) hx29
  have hc29r : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993034109/10000000000) := cos_encl2 _ (6369/2048) (isub (-9996742591/10000000000) (-9993034109/10000000000) (imul_py (-9994966657/10000000000) (-9994810043/10000000000) pt278.1 hd29.1 (by norm_num)) (imul_px (-887967/5000000000) (887967/5000000000) pt278.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (373192993/10000000000) := sin_encl2 _ (6369/2048) (iadd (261283009/10000000000) (373192993/10000000000) (imul_nn (63447103/2000000000) (317240487/10000000000) pt278.2 hd29.1 (by norm_num)) (imul_nx (-27976253/5000000000) (27976253/5000000000) pt278.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9993034109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (373192993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1670936663/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1648486911/10000000000) := imul_px (-1670936663/10000000000) (-1648486911/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (21551093/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (12475701/2000000000) := imul_nn (21551093/5000000000) (12475701/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-74887577/1000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (15083541/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4068780247/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4880939623/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2717871/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp280 rp281 h1 h2
  have hx30r : (389617363661436474577/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (19485459799547653553/409600000000000000) := imul_nn (389617363661436474577/8192000000000000000) (19485459799547653553/409600000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (1876077/524288) (1882003/524288) hx30r (by norm_num)
  have hd30 := dtrig _ (1835/512) (2963/524288) (by norm_num) hx30
  have hc30r : (-9061497563/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4506482537/5000000000) := cos_encl2 _ (1835/512) (isub (-9061497563/10000000000) (-4506482537/5000000000) (imul_py (-225932587/250000000) (-9037159157/10000000000) pt279.1 hd30.1 (by norm_num)) (imul_nx (-24194083/10000000000) (24194083/10000000000) pt279.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4332095673/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229879133/10000000000) := sin_encl2 _ (1835/512) (iadd (-4332095673/10000000000) (-4229879133/10000000000) (imul_py (-4281021587/10000000000) (-4280953219/10000000000) pt279.2 hd30.1 (by norm_num)) (imul_nx (-25537043/5000000000) (25537043/5000000000) pt279.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-9061497563/10000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4506482537/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4332095673/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4229879133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-185947211/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-365019983/2500000000) := imul_px (-185947211/1250000000) (-365019983/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-11112141/156250000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-17130771/250000000) := imul_px (-11112141/156250000) (-17130771/250000000) hp30 hs30 (by norm_num)
  have hS30 : (-1118226729/5000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1384662227/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3357603223/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4195708783/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have e1 := imul_nx (321825791/5000000000) (1048337559/10000000000) hM hS30 (by norm_num)
  have e2 := imul_nn (1878044541/400000000) (29342304221/5000000000) hT hI30 (by norm_num)
  have e3 := icmul (-557841633/125000000) (-1095059949/250000000) (((30:ℕ)):ℝ) (by positivity) hr30 (by norm_num)
  have hPR : (2967434467/10000000000) ≤ PRe 30 σ t ∧ PRe 30 σ t ≤ (15930548041/10000000000) := iadd (2967434467/10000000000) (15930548041/10000000000) (iadd (47594765107/10000000000) (59732946001/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-31280863919/10000000000) (-19362452647/10000000000) hT hS30 (by norm_num)
  have f2 := imul_py (-1966738493/10000000000) (-1560760873/10000000000) hM hI30 (by norm_num)
  have f3 := icmul (-33336423/15625000) (-51392313/25000000) (((30:ℕ)):ℝ) (by positivity) hi30 (by norm_num)
  have hPI : (-4581588923/5000000000) ≤ PIm 30 σ t ∧ PIm 30 σ t ≤ (1969798283/5000000000) := isub (-4581588923/5000000000) (1969798283/5000000000) (isub (-14860051523/5000000000) (-8697857077/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (67870903/1000000000) (348651021/5000000000) hM hr30 (by norm_num)
  have u2 := imul_px (-2486775617/2500000000) (-9581939503/10000000000) hT hi30 (by norm_num)
  have hY := iadd (-4634196719/5000000000) (-8884637461/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20806476013/10000000000) (-2552132209/1250000000) hT hr30 (by norm_num)
  have v2 := imul_nx (318525273/10000000000) (33336423/1000000000) hM hi30 (by norm_num)
  have hYI := isub (-21139840243/10000000000) (-4147116589/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-244852359593/1250000000) (-391571588069/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8739700317/10000000000) (4917240143/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (7146572721/250000000) (72847381397/2500000000) hw hr30 (by norm_num)
  have g2 := imul_px (-699405643/10000000000) (-299435609/5000000000) hwi hi30 (by norm_num)
  have hZ := iadd (285163503197/10000000000) (29079065437/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-292591069/2000000000) (-159508263/1250000000) hwi hr30 (by norm_num)
  have g4 := imul_nx (67079232053/5000000000) (34826674483/2500000000) hw hi30 (by norm_num)
  have hZI := isub (-140769653277/10000000000) (-13543453021/1000000000) g3 g4 (by norm_num)
  have hPR2 : (8201874039/10000000000) ≤ PRe2 30 σ t ∧ PRe2 30 σ t ≤ (10686248289/5000000000) := PRe2_encl 30 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (813586811/10000000000) ≤ PIm2 30 σ t ∧ PIm2 30 σ t ≤ (706665483/500000000) := PIm2_encl 30 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8201874039/10000000000)^2 ≤ PRe2 30 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (813586811/10000000000)^2 ≤ PIm2 30 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 30 σ t (17/32) (137/256) (28645/2048) (1377113/8388608) (8201874039/10000000000) (813586811/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp30.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp169 rp170 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt221.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt221.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt221.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt221.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1664826343/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6636753149/10000000000) := imul_px (-1664826343/2500000000) (-6636753149/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1826446941/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-902446127/5000000000) := imul_px (-1826446941/10000000000) (-902446127/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (835173657/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3363246851/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1826446941/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-902446127/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp171 rp172 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt222.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt222.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt222.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt222.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5227088463/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-649664497/1250000000) := imul_px (-5227088463/10000000000) (-649664497/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1871594433/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1900121811/10000000000) := imul_nn (1871594433/10000000000) (1900121811/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-377278767/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-14672553/80000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (11286873/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (95229557/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp173 rp174 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt223.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt223.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt223.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt223.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (407286071/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (821438763/2000000000) := imul_nn (407286071/1000000000) (821438763/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (299652043/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (243091621/1000000000) := imul_nn (299652043/1250000000) (243091621/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3498347/16000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (227312469/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (610590959/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2526145767/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp175 rp176 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt224.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt224.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt224.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt224.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3690416577/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1828009359/5000000000) := imul_px (-3690416577/10000000000) (-1828009359/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-83181887/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2046468107/10000000000) := imul_px (-83181887/400000000) (-2046468107/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-751974851/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-345723507/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (362816661/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (23983883/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp177 rp178 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt225.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt225.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt225.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt225.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (75864793/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (152869999/400000000) := imul_nn (75864793/200000000) (152869999/400000000) hp6 hc6 (by norm_num)
  have hi6 : (-79968681/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-73727813/2500000000) := imul_px (-79968681/2500000000) (-73727813/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (572322487/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2438855947/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (42941937/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23095801/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp179 rp180 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt226.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt226.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt226.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt226.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1714330469/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-336301953/2000000000) := imul_px (-1714330469/10000000000) (-336301953/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (612418111/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3096490519/10000000000) := imul_nn (612418111/2000000000) (3096490519/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (574959479/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (378673091/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (776258123/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3281256927/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp181 rp182 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt227.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt227.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt227.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt227.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2297308729/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2261963723/10000000000) := imul_px (-2297308729/10000000000) (-2261963723/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-591580879/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1165455741/5000000000) := imul_px (-591580879/2500000000) (-1165455741/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-6889397/40000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1504617541/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (46169311/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (190069089/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp183 rp184 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt228.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt228.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt228.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt228.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2342485547/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (594447733/2500000000) := imul_nn (2342485547/10000000000) (594447733/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-992266049/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1949600177/10000000000) := imul_px (-992266049/5000000000) (-1949600177/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (620136297/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (873173391/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-622911561/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-249813683/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp185 rp186 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt229.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt229.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt229.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt229.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1024995921/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2084938709/10000000000) := imul_nn (1024995921/5000000000) (2084938709/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2020946059/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2055864139/10000000000) := imul_nn (2020946059/10000000000) (2055864139/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2670128139/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (29581121/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (775122937/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1056609407/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp187 rp188 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt230.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt230.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt230.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt230.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1435964657/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-701526997/5000000000) := imul_px (-1435964657/10000000000) (-701526997/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (293528453/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2382168059/10000000000) := imul_nn (293528453/1250000000) (2382168059/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (617081741/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (777529053/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3123350561/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1719388733/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt231.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt231.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt231.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt231.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2601668739/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-643113603/2500000000) := imul_px (-2601668739/10000000000) (-643113603/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-500185939/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-47379247/1000000000) := imul_px (-500185939/10000000000) (-47379247/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1367505257/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-508698153/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1311582311/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (741246249/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp191 rp192 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt232.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt232.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt232.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt232.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-337920987/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-162038821/2500000000) := imul_px (-337920987/5000000000) (-162038821/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2448352529/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-241822147/1000000000) := imul_px (-2448352529/10000000000) (-241822147/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2043347231/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-166555159/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (174812093/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (273381763/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp193 rp194 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt233.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt233.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt233.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt233.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (104461827/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (852197769/5000000000) := imul_nn (104461827/625000000) (852197769/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-219426431/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1722336047/10000000000) := imul_px (-219426431/1250000000) (-1722336047/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-371957999/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (9710987/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-316119871/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1175572521/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp195 rp196 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt234.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt234.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt234.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt234.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2289688039/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2317538169/10000000000) := imul_nn (2289688039/10000000000) (2317538169/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (92535389/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (19750283/500000000) := imul_nn (92535389/2500000000) (19750283/500000000) hp15 hs15 (by norm_num)
  have hS15 : (47943251/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2356382117/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1210457799/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-780566861/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp197 rp198 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt235.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt235.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt235.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt235.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (26854141/250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1104136949/10000000000) := imul_nn (26854141/250000000) (1104136949/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (391908563/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (995486733/5000000000) := imul_nn (391908563/2000000000) (995486733/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (4674837/15625000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1730259533/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (93635627/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (242081321/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp199 rp200 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt236.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt236.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt236.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt236.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-749642243/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-144426521/2000000000) := imul_px (-749642243/10000000000) (-144426521/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (51018989/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (41409283/200000000) := imul_nn (51018989/250000000) (41409283/200000000) hp17 hs17 (by norm_num)
  have hS17 : (2242253437/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2738386461/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (87182643/312500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (656174151/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp201 rp202 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt237.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt237.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt237.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt237.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-194181989/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1911369447/10000000000) := imul_px (-194181989/1000000000) (-1911369447/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (86384521/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (446398467/5000000000) := imul_nn (86384521/1000000000) (446398467/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (300433547/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (413508507/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1826844893/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4173667689/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp203 rp204 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt238.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt238.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt238.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt238.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1961472047/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1932523939/10000000000) := imul_px (-1961472047/10000000000) (-1932523939/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-338145889/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-649482283/10000000000) := imul_px (-338145889/5000000000) (-649482283/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-3322077/20000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-44220277/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (372174751/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1762092703/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp205 rp206 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt239.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt239.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt239.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt239.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1018283207/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-247201551/2500000000) := imul_px (-1018283207/10000000000) (-247201551/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-218286309/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1715737127/10000000000) := imul_px (-218286309/1250000000) (-1715737127/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2679321707/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2094313129/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (76944221/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1808448279/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp207 rp208 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt240.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt240.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt240.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt240.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (18287751/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (158027967/5000000000) := imul_nn (18287751/625000000) (158027967/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1938216261/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-382431713/2000000000) := imul_px (-1938216261/10000000000) (-382431713/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2386717691/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-355651439/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-28284349/400000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-51855143/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp209 rp210 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt241.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt241.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt241.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt241.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (679016923/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (86765907/625000000) := imul_nn (679016923/5000000000) (86765907/625000000) hp22 hc22 (by norm_num)
  have hi22 : (-6648769/50000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-162454271/1250000000) := imul_px (-6648769/50000000) (-162454271/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-205736769/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-390002683/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-81474501/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-701672227/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp211 rp212 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt242.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt242.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt242.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt242.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (364954659/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1850101501/10000000000) := imul_nn (364954659/2000000000) (1850101501/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-137129237/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-62874249/2500000000) := imul_px (-137129237/5000000000) (-62874249/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (15921789/200000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (730049409/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2311120999/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-33096829/200000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3062609/16777216) := rpow_mid 24 (by norm_num) rp213 rp214 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt243.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt243.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt243.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt243.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1617045183/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1645984859/10000000000) := imul_nn (1617045183/10000000000) (1645984859/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (779631943/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (403650249/5000000000) := imul_nn (779631943/10000000000) (403650249/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2413134633/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3106083677/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-47859033/312500000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-105942619/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2996429/16777216) := rpow_mid 25 (by norm_num) rp215 rp216 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt244.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt244.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt244.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt244.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (909600689/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (234468729/2500000000) := imul_nn (909600689/10000000000) (234468729/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (187619573/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1530182469/10000000000) := imul_nn (187619573/1250000000) (1530182469/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1661367661/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4043958593/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-3816559/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (682641517/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2934191/16777216) := rpow_mid 26 (by norm_num) rp217 rp218 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt245.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt245.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt245.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt245.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-11501247/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (4034923/5000000000) := imul_px (-11501247/10000000000) (4034923/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1726756903/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1748922881/10000000000) := imul_nn (1726756903/10000000000) (1748922881/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (132449363/400000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4052028439/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1696224431/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1215782199/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (718881/4194304) := rpow_mid 27 (by norm_num) rp219 rp220 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377548000511496997637/8192000000000000000) := imul_nn (23591188307243972249/512000000000000000) (377548000511496997637/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195827/1048576) (2207373/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1075/512) (5773/1048576) (by norm_num) hx27
  have hc27r : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997476907/10000000000) := cos_encl2 _ (1075/512) (isub (-509262413/1000000000) (-4997476907/10000000000) (imul_py (-4036071/8000000) (-5045012287/10000000000) pt246.1 hd27.1 (by norm_num)) (imul_px (-2376769/500000000) (2376769/500000000) pt246.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082730139/1250000000) := sin_encl2 _ (1075/512) (iadd (4303079079/5000000000) (1082730139/1250000000) (imul_nn (8633934207/10000000000) (8634065063/10000000000) pt246.2 hd27.1 (by norm_num)) (imul_nx (-27776049/10000000000) (27776049/10000000000) pt246.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4997476907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1082730139/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-54553013/625000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-422791171/5000000000) := imul_px (-54553013/625000000) (-422791171/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (1456177889/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1484592677/10000000000) := imul_nn (1456177889/10000000000) (1484592677/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2438385867/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3206446097/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (39405029/125000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (156646283/400000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2820101/16777216) := rpow_mid 28 (by norm_num) rp282 rp283 h1 h2
  have hx28r : (95406013433054267927/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47714252906775405189/1024000000000000000) := imul_nn (95406013433054267927/2048000000000000000) (47714252906775405189/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (682273/262144) (685279/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2671/1024) (1503/262144) (by norm_num) hx28
  have hc28r : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858259477/1000000000) := cos_encl2 _ (2671/1024) (isub (-432051073/500000000) (-858259477/1000000000) (imul_py (-861187889/1000000000) (-430586867/500000000) pt247.1 hd28.1 (by norm_num)) (imul_px (-2914257/1000000000) (2914257/1000000000) pt247.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (256612181/500000000) := sin_encl2 _ (2671/1024) (iadd (503340783/1000000000) (256612181/500000000) (imul_nn (317673997/625000000) (2541433749/5000000000) pt247.2 hd28.1 (by norm_num)) (imul_nx (-24688061/5000000000) (24688061/5000000000) pt247.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-858259477/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (256612181/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1452478961/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-142399871/1000000000) := imul_px (-1452478961/10000000000) (-142399871/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (417564061/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (86268457/1000000000) := imul_nn (417564061/5000000000) (86268457/1000000000) hp28 hs28 (by norm_num)
  have hS28 : (492953453/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1782447387/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1993765221/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (955768329/2000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2767635/16777216) := rpow_mid 29 (by norm_num) rp284 rp285 h1 h2
  have hx29r : (24102682639057661233/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3085870713700350147/65536000000000000) := imul_nn (24102682639057661233/512000000000000000) (3085870713700350147/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (405393/131072) (406895/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (3173/1024) (751/131072) (by norm_num) hx29
  have hc29r : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988148981/10000000000) := cos_encl2 _ (3173/1024) (isub (-9993234383/10000000000) (-9988148981/10000000000) (imul_py (-124884671/125000000) (-2497652421/2500000000) pt248.1 hd29.1 (by norm_num)) (imul_px (-2460703/10000000000) (2460703/10000000000) pt248.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (486710173/10000000000) := sin_encl2 _ (3173/1024) (iadd (186107671/5000000000) (486710173/10000000000) (imul_nn (13420601/312500000) (429466283/10000000000) pt248.2 hd29.1 (by norm_num)) (imul_nx (-5724389/1000000000) (5724389/1000000000) pt248.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9993234383/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9988148981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (186107671/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (486710173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-103032683/625000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1626150569/10000000000) := imul_px (-103032683/625000000) (-1626150569/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (12119927/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (80289609/10000000000) := imul_nn (12119927/2000000000) (80289609/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-331308011/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (78148409/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (4048130077/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2429565627/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-72653599/10000000000) (308012917/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (14148441931/2500000000) (67947761541/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-2987947807/625000000) (-47158366501/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (8713949213/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (21097407957/10000000000) := iadd (8713949213/10000000000) (21097407957/10000000000) (iadd (452168913/80000000) (34127887229/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9265704733/10000000000) (27319747/125000000) hT hS29 (by norm_num)
  have f2 := imul_py (-1129368397/5000000000) (-1865934957/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (351477883/2000000000) (2328398661/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-9728168437/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (2686927139/10000000000) := isub (-9728168437/10000000000) (2686927139/10000000000) (isub (-462485611/625000000) (2222158277/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (749553777/10000000000) (38315279/500000000) hM hr29 (by norm_num)
  have u2 := imul_nn (211799127/2500000000) (224546279/2000000000) hT hi29 (by norm_num)
  have hY := iadd (319350057/2000000000) (75561479/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5763038543/2500000000) (-22733950203/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-37322123/10000000000) (-6983161/2500000000) hM hi29 (by norm_num)
  have hYI := isub (-2878027691/1250000000) (-283707851/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391578851253/2000000000) (-489233384281/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2457461357/2500000000) (10924625397/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (39778357311/1250000000) (161381678603/5000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (7446063/1250000000) (87713391/10000000000) hwi hi29 (by norm_num)
  have hZ := iadd (19892901687/625000000) (322851070597/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-360189909/2000000000) (-1598480873/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-1571985643/1000000000) (-5929472903/5000000000) hw hi29 (by norm_num)
  have hZI := isub (10057996261/10000000000) (14121375557/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4342023447/5000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (21226765777/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1649047891/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (14239616569/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4342023447/5000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1649047891/10000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (137/256) (69/128) (114553/8192) (2767635/16777216) (4342023447/5000000000) (1649047891/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp169 rp170 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt251.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt251.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt251.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt251.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-665476039/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3316196617/5000000000) := imul_px (-665476039/1000000000) (-3316196617/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-460575359/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-910743519/5000000000) := imul_px (-460575359/2500000000) (-910743519/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (334523961/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1683803383/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-460575359/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-910743519/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp171 rp172 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt252.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt252.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt252.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt252.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5233312893/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2601961057/5000000000) := imul_px (-5233312893/10000000000) (-2601961057/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1854266171/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (14701533/78125000) := imul_nn (1854266171/10000000000) (14701533/78125000) hp3 hs3 (by norm_num)
  have hS3 : (-1888073283/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-459078837/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2392947/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (30154593/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp173 rp174 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt253.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt253.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt253.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt253.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1015344057/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2047503033/5000000000) := imul_nn (1015344057/2500000000) (2047503033/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (120887579/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2450262161/10000000000) := imul_nn (120887579/500000000) (2450262161/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (434660589/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1129345359/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (485943263/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2510571347/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp175 rp176 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt254.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt254.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt254.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt254.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1839581393/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3645005897/10000000000) := imul_px (-1839581393/5000000000) (-3645005897/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1049516297/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2066379833/10000000000) := imul_px (-1049516297/5000000000) (-2066379833/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1505859841/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1386315179/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (330683721/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (222095757/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp177 rp178 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt255.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt255.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt255.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt255.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (759009057/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3823415227/10000000000) := imul_nn (759009057/2000000000) (3823415227/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-37170397/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-272792661/10000000000) := imul_px (-37170397/1250000000) (-272792661/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (572296361/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (152318753/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6664109/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (171398853/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp179 rp180 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt256.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt256.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt256.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt256.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-216760501/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-212597593/1250000000) := imul_px (-216760501/1250000000) (-212597593/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (762779047/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (617157299/2000000000) := imul_nn (762779047/2500000000) (617157299/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (138775359/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (92039913/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3084436733/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (814296337/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp181 rp182 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt257.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt257.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt257.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt257.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2281150393/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-561476623/2500000000) := imul_px (-2281150393/10000000000) (-561476623/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2381817959/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2346472841/10000000000) := imul_px (-2381817959/10000000000) (-2346472841/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1726048957/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-377396797/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (351309387/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (910712507/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp183 rp184 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt258.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt258.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt258.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt258.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (294624169/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1195984467/5000000000) := imul_nn (294624169/1250000000) (1195984467/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1966978537/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1932476063/10000000000) := imul_px (-1966978537/10000000000) (-1932476063/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (126188879/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (441190873/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1264359763/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-255440889/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp185 rp186 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt259.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt259.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt259.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt259.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1017199833/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (517138531/2500000000) := imul_nn (1017199833/5000000000) (517138531/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (509353487/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2071572531/10000000000) := imul_nn (509353487/2500000000) (2071572531/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2665344061/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (295093587/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (154610837/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (41992359/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp187 rp188 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt260.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt260.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt260.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt260.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1454224729/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-355415199/2500000000) := imul_px (-1454224729/10000000000) (-355415199/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2337172831/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (237089997/1000000000) := imul_nn (2337172831/10000000000) (237089997/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (302779833/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (764637537/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (388778377/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (684141789/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp189 rp190 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt261.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt261.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt261.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt261.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2597576237/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2568286071/10000000000) := imul_px (-2597576237/10000000000) (-2568286071/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-521569443/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-49532243/1000000000) := imul_px (-521569443/10000000000) (-49532243/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-277291381/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1039010997/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2588657573/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (585077303/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp191 rp192 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt262.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt262.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt262.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt262.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-130943003/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-626462777/10000000000) := imul_px (-130943003/2000000000) (-626462777/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-122705419/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-605977927/2500000000) := imul_px (-122705419/500000000) (-605977927/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-25514649/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-832736887/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (134549193/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (501474807/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp193 rp194 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt263.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt263.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt263.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt263.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (421687641/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1719467267/10000000000) := imul_nn (421687641/2500000000) (1719467267/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-108771651/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-853798833/5000000000) := imul_px (-108771651/625000000) (-853798833/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-88605339/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (53993493/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1605797223/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1206122859/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp195 rp196 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt264.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt264.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt264.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt264.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (285768503/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1157088543/5000000000) := imul_nn (285768503/1250000000) (1157088543/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (39018971/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (415421211/10000000000) := imul_nn (39018971/1000000000) (415421211/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (482931667/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2368170579/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1215607513/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-49418853/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp197 rp198 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt265.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt265.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt265.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt265.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1055572301/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1085990083/10000000000) := imul_nn (1055572301/10000000000) (1085990083/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (123090111/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (80044463/400000000) := imul_nn (123090111/625000000) (80044463/400000000) hp16 hs16 (by norm_num)
  have hS16 : (2987298969/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1727080331/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (753834263/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1210409927/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp199 rp200 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt266.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt266.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt266.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt266.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-768743653/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-741107743/10000000000) := imul_px (-768743653/10000000000) (-741107743/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2033797403/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2063597411/10000000000) := imul_nn (2033797403/10000000000) (2063597411/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (554638829/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2713052919/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1393815833/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1637003669/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp201 rp202 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt267.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt267.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt267.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt267.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-487441811/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-959775497/5000000000) := imul_px (-487441811/2500000000) (-959775497/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (84616133/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (874657761/10000000000) := imul_nn (84616133/1000000000) (874657761/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (33598509/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (31740077/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (908448249/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4148665099/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp203 rp204 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt268.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt268.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt268.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt268.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-977502207/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-120366321/625000000) := imul_px (-977502207/5000000000) (-120366321/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-695469219/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-668268749/10000000000) := imul_px (-695469219/10000000000) (-668268749/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-843108171/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1132359211/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2938323777/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (69607927/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp205 rp206 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt269.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt269.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt269.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt269.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1001093523/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-243022843/2500000000) := imul_px (-1001093523/10000000000) (-243022843/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-70234809/400000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1725590139/10000000000) := imul_px (-70234809/400000000) (-1725590139/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-537461973/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2104450583/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (73903347/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1754806211/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp207 rp208 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt270.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt270.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt270.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt270.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (19453799/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (334970861/10000000000) := imul_nn (19453799/625000000) (334970861/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-967618887/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1909011803/10000000000) := imul_px (-967618887/5000000000) (-1909011803/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2376049081/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-884739861/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-376392111/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-19275699/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp209 rp210 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt271.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt271.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt271.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt271.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (274269601/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (700877901/5000000000) := imul_nn (274269601/2000000000) (700877901/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1315681407/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-642705493/5000000000) := imul_px (-1315681407/10000000000) (-642705493/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-251175269/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-4596549/125000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2068465629/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-719808289/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp211 rp212 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt272.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt272.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt272.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt272.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (913737849/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (370518989/2000000000) := imul_nn (913737849/5000000000) (370518989/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-255152381/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-46578583/2000000000) := imul_px (-255152381/10000000000) (-46578583/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (411387311/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (59394841/400000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-232361801/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1672509493/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3062609/16777216) := rpow_mid 24 (by norm_num) rp213 rp214 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt273.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt273.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt273.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt273.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (321702881/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1637282729/10000000000) := imul_nn (321702881/2000000000) (1637282729/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (398651297/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (51536629/625000000) := imul_nn (398651297/5000000000) (51536629/625000000) hp24 hs24 (by norm_num)
  have hS24 : (2431289027/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1561076877/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-190789427/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-847923429/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2996429/16777216) := rpow_mid 25 (by norm_num) rp215 rp216 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt274.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt274.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt274.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt274.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (223379927/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (115161041/1250000000) := imul_nn (223379927/2500000000) (115161041/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (1510940049/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (153986699/1000000000) := imul_nn (1510940049/10000000000) (153986699/1000000000) hp25 hs25 (by norm_num)
  have hS25 : (664961747/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2021721041/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-15375367/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (691943561/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2934191/16777216) := rpow_mid 26 (by norm_num) rp217 rp218 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt275.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt275.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt275.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt275.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-15140301/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-529413/500000000) := imul_px (-15140301/5000000000) (-529413/500000000) hp26 hc26 (by norm_num)
  have hi26 : (863267703/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (874454291/5000000000) := imul_nn (863267703/5000000000) (874454291/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3294528133/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2016426911/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1711160039/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2440852143/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (718881/4194304) := rpow_mid 27 (by norm_num) rp219 rp220 h1 h2
  have hx27r : (47193500063910705919/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (47193500063910705919/1024000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2206965/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2161/1024) (5899/1048576) (by norm_num) hx27
  have hc27r : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5089198137/10000000000) := cos_encl2 _ (2161/1024) (isub (-5185809817/10000000000) (-5089198137/10000000000) (imul_py (-5137544627/10000000000) (-5137463327/10000000000) pt276.1 hd27.1 (by norm_num)) (imul_px (-4826519/1000000000) (4826519/1000000000) pt276.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (67252149/78125000) := sin_encl2 _ (2161/1024) (iadd (8550334481/10000000000) (67252149/78125000) (imul_nn (4289618447/5000000000) (8579372659/10000000000) pt276.2 hd27.1 (by norm_num)) (imul_nx (-28902413/10000000000) (28902413/10000000000) pt276.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5089198137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (67252149/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-88881973/1000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-53818859/625000000) := imul_px (-88881973/1000000000) (-53818859/625000000) hp27 hc27 (by norm_num)
  have hi27 : (1446732419/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1475411747/10000000000) := imul_nn (1446732419/10000000000) (1475411747/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2405708403/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1585876039/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1578946229/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (391626389/1000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2820101/16777216) := rpow_mid 28 (by norm_num) rp282 rp283 h1 h2
  have hx28r : (190857011626995888337/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (190857011626995888337/4096000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (685149/262144) (688035/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1341/512) (1443/262144) (by norm_num) hx28
  have hc28r : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159595607/2500000000) := cos_encl2 _ (1341/512) (isub (-4346725217/5000000000) (-2159595607/2500000000) (imul_py (-4332991039/5000000000) (-270807837/312500000) pt277.1 hd28.1 (by norm_num)) (imul_px (-6867089/2500000000) (6867089/2500000000) pt277.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5037768431/10000000000) := sin_encl2 _ (1341/512) (iadd (1235571789/2500000000) (5037768431/10000000000) (imul_nn (623748749/1250000000) (998013119/2000000000) pt277.2 hd28.1 (by norm_num)) (imul_nx (-11925709/2500000000) (11925709/2500000000) pt277.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2159595607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5037768431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-730645903/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1433254833/10000000000) := imul_px (-730645903/5000000000) (-1433254833/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (16400193/200000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (84680413/1000000000) := imul_nn (16400193/200000000) (84680413/1000000000) hp28 hs28 (by norm_num)
  have hS28 : (944416597/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (347699449/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (994475527/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (238153401/500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2767635/16777216) := rpow_mid 29 (by norm_num) rp284 rp285 h1 h2
  have hx29r : (48216729901541523623/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (154329902479981371/3276800000000000) := imul_nn (48216729901541523623/1024000000000000000) (154329902479981371/3276800000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1627529/524288) (1633399/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6369/2048) (2935/524288) (by norm_num) hx29
  have hc29r : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993034109/10000000000) := cos_encl2 _ (6369/2048) (isub (-9996742591/10000000000) (-9993034109/10000000000) (imul_py (-9994966657/10000000000) (-9994810043/10000000000) pt278.1 hd29.1 (by norm_num)) (imul_px (-887967/5000000000) (887967/5000000000) pt278.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (373192993/10000000000) := sin_encl2 _ (6369/2048) (iadd (261283009/10000000000) (373192993/10000000000) (imul_nn (63447103/2000000000) (317240487/10000000000) pt278.2 hd29.1 (by norm_num)) (imul_nx (-27976253/5000000000) (27976253/5000000000) pt278.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9993034109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (373192993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-206137707/1250000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1626945907/10000000000) := imul_px (-206137707/1250000000) (-1626945907/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (10634741/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (15390843/2500000000) := imul_nn (10634741/2500000000) (15390843/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-704685059/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (55775669/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (251277567/625000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (150769731/312500000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-51853943/10000000000) (163784223/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (2810996009/500000000) (16870308377/2500000000) hT hI29 (by norm_num)
  have e3 := icmul (-5977993503/1250000000) (-47181431303/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (8344118213/10000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (20627370651/10000000000) := iadd (8344118213/10000000000) (20627370651/10000000000) (iadd (56168066237/10000000000) (33904400977/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1971260109/2000000000) (312049617/2000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2242699749/10000000000) (-231646507/1250000000) hM hI29 (by norm_num)
  have f3 := icmul (308407489/2500000000) (446334447/2500000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-9788466277/10000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (1284658939/5000000000) := isub (-9788466277/10000000000) (1284658939/5000000000) (isub (-8003128489/10000000000) (1901473917/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (749920379/10000000000) (383287299/5000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (23793779/400000000) (430537791/5000000000) hT hi29 (by norm_num)
  have hY := iadd (672382427/5000000000) (81382509/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11532841049/5000000000) (-4550086291/2000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-28617349/10000000000) (-19607803/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-4609214859/2000000000) (-11360907053/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979408065081/5000000000) (-1957855193763/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9832162857/10000000000) (5463600159/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (318532449399/10000000000) (64605738481/2000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (20912501/5000000000) (6727153/1000000000) hwi hi29 (by norm_num)
  have hZ := iadd (318574274401/10000000000) (64619192787/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-901003207/5000000000) (-1599639711/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-12059132611/10000000000) (-208212829/250000000) hw hi29 (by norm_num)
  have hZI := isub (3263253373/5000000000) (104594929/100000000) g3 g4 (by norm_num)
  have hPR2 : (211143411/250000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (10441712451/5000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (318239021/2000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (14122411041/10000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (211143411/250000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (318239021/2000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (137/256) (69/128) (28645/2048) (2767635/16777216) (211143411/250000000) (318239021/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp286 rp287 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt63.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt63.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1662273677/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1325359771/2000000000) := imul_px (-1662273677/2500000000) (-1325359771/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1792059053/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-885576959/5000000000) := imul_px (-1792059053/10000000000) (-885576959/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (837726323/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (674640229/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1792059053/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-885576959/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp288 rp289 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt66.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt66.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt66.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt66.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-41525583/80000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5161283061/10000000000) := imul_px (-41525583/80000000) (-5161283061/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (380383109/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (385913977/2000000000) := imul_nn (380383109/2000000000) (385913977/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1839792583/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-447020479/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (27464123/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (158415967/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp290 rp291 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt69.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt69.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt69.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt69.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2036059589/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4105648157/10000000000) := imul_nn (2036059589/5000000000) (4105648157/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (234894417/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2381421253/10000000000) := imul_nn (234894417/1000000000) (2381421253/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (446465319/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2317566241/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1229400331/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (126991861/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp292 rp293 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt72.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt72.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-922332369/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-365468663/1000000000) := imul_px (-922332369/2500000000) (-365468663/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-101380703/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-996944473/5000000000) := imul_px (-101380703/500000000) (-996944473/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1457002881/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1337120389/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (215593301/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (272974137/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp294 rp295 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt75.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt75.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt75.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt75.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3762794907/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3791410479/10000000000) := imul_nn (3762794907/10000000000) (3791410479/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-362423769/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-336648293/10000000000) := imul_px (-362423769/10000000000) (-336648293/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1152896013/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (245429009/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (68762833/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (209299981/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp296 rp297 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-51956819/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1629647569/10000000000) := imul_px (-51956819/312500000) (-1629647569/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3059943883/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (193393221/625000000) := imul_nn (3059943883/10000000000) (193393221/625000000) hp7 hs7 (by norm_num)
  have hS7 : (321586909/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (824642521/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (782176679/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3303591517/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp298 rp299 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt81.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1155229789/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1137601639/5000000000) := imul_px (-1155229789/5000000000) (-1137601639/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-231611773/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-570214083/2500000000) := imul_px (-231611773/1000000000) (-570214083/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1302567/7812500) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1450560757/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (406294493/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (204547037/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp300 rp301 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt84.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt84.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt84.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt84.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2294743807/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2329495031/10000000000) := imul_nn (2294743807/10000000000) (2329495031/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2000389109/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-196599431/1000000000) := imul_px (-2000389109/10000000000) (-196599431/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (627458047/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (439467137/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1187800123/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-7546073/80000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp302 rp303 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt87.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt87.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt87.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt87.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2062049473/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1048269567/5000000000) := imul_nn (2062049473/10000000000) (1048269567/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (61616031/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1003052771/5000000000) := imul_nn (61616031/312500000) (1003052771/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (8404711/31250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (11622943/39062500) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (783912869/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1062846417/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp304 rp305 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt90.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt90.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt90.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt90.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-692198709/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-84517511/625000000) := imul_px (-692198709/5000000000) (-84517511/625000000) hp11 hc11 (by norm_num)
  have hi11 : (2348831997/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (476433593/2000000000) := imul_nn (2348831997/10000000000) (476433593/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (652555051/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (101449577/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1566372433/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1722507191/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp306 rp307 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt93.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt93.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt93.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt93.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-161492427/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2555136259/10000000000) := imul_px (-161492427/625000000) (-2555136259/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-22704223/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-427800003/10000000000) := imul_px (-22704223/500000000) (-427800003/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-127876873/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-931943027/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1339330203/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3017214379/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp308 rp309 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt96.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt96.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt96.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt96.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-70944877/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-170288433/2500000000) := imul_px (-70944877/1000000000) (-170288433/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2412934641/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2382701801/10000000000) := imul_px (-2412934641/10000000000) (-2382701801/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-795287/4000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1613096759/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (53145153/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (317256289/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp310 rp311 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt99.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt99.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt99.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt99.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1624531937/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (331464989/2000000000) := imul_nn (1624531937/10000000000) (331464989/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-882900419/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-216608977/1250000000) := imul_px (-882900419/5000000000) (-216608977/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-363685563/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (22114093/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1500075073/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-549179619/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp312 rp313 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt102.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt102.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt102.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt102.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2272169977/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2299505231/10000000000) := imul_nn (2272169977/10000000000) (2299505231/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (324925307/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (8742369/250000000) := imul_nn (324925307/10000000000) (8742369/250000000) hp15 hs15 (by norm_num)
  have hS15 : (954242207/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2343733417/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-587574883/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-374332239/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp314 rp315 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt105.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt105.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt105.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt105.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (8777707/80000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1127873317/10000000000) := imul_nn (8777707/80000000) (1127873317/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1918365379/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (390006887/2000000000) := imul_nn (1918365379/10000000000) (390006887/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (3005697789/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1735803367/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (743215613/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1201369957/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp316 rp317 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt108.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt108.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt108.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt108.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-351824493/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-676241689/10000000000) := imul_px (-351824493/5000000000) (-676241689/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2031470773/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2060805651/10000000000) := imul_nn (2031470773/10000000000) (2060805651/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2302048803/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (559073009/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1387343193/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (407771951/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp318 rp319 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt111.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt111.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt111.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt111.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-951615031/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-936469353/5000000000) := imul_px (-951615031/5000000000) (-936469353/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (890123793/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (36761117/400000000) := imul_nn (890123793/10000000000) (36761117/400000000) hp18 hs18 (by norm_num)
  have hS18 : (398818741/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (922426339/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3664810179/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4181203533/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp320 rp321 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt114.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt114.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt114.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt114.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1951350141/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1922972773/10000000000) := imul_px (-1951350141/10000000000) (-1922972773/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-315334561/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-604514881/10000000000) := imul_px (-315334561/5000000000) (-604514881/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-7762657/50000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-500273217/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3034141057/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (894172163/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp322 rp323 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt117.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt117.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt117.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt117.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-520225131/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1011385287/10000000000) := imul_px (-520225131/5000000000) (-1011385287/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1705754733/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-837801771/5000000000) := imul_px (-1705754733/10000000000) (-837801771/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1296490831/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2011931721/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (332096581/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (190108511/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp324 rp325 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt120.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt120.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt120.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt120.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (125553739/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (137035841/5000000000) := imul_nn (125553739/5000000000) (137035841/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1920788709/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1895338903/10000000000) := imul_px (-1920788709/10000000000) (-1895338903/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-292734273/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1737860039/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-118480477/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (5746207/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp326 rp327 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt123.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt123.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt123.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt123.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (262974471/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1344616393/10000000000) := imul_nn (262974471/2000000000) (1344616393/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1341329817/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-327897909/2500000000) := imul_px (-1341329817/10000000000) (-327897909/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-1027001829/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-196621823/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-966866101/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1305845429/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp328 rp329 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt126.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt126.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt126.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt126.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (898265451/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (910954613/5000000000) := imul_nn (898265451/5000000000) (910954613/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-19327963/625000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-286206669/10000000000) := imul_px (-19327963/625000000) (-286206669/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (769529073/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (71433279/500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-224297961/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-796026049/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp330 rp331 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt129.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt129.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt129.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt129.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1612894513/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (820668149/5000000000) := imul_nn (1612894513/10000000000) (820668149/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (1473797/20000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (95505071/1250000000) := imul_nn (1473797/20000000) (95505071/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (1191211793/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1535000939/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-150608111/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-82801153/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp332 rp333 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt132.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt132.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt132.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt132.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (929565439/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (95726157/1000000000) := imul_nn (929565439/10000000000) (95726157/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (1462803661/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1491503027/10000000000) := imul_nn (1462803661/10000000000) (1491503027/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (132479561/400000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (503407931/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-43277449/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (663491497/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp334 rp335 h1 h2
  have hx26r : (46620103362535863933/1024000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373048795507024602119/8192000000000000000) := imul_nn (46620103362535863933/1024000000000000000) (373048795507024602119/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1619725/1048576) (1631475/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3175/2048) (5875/1048576) (by norm_num) hx26
  have hc26r : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (130517903/5000000000) := cos_encl2 _ (3175/2048) (isub (148999407/10000000000) (130517903/5000000000) (imul_nn (205015997/10000000000) (12813701/625000000) pt135.1 hd26.1 (by norm_num)) (imul_px (-5601659/1000000000) (5601659/1000000000) pt135.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999523413/5000000000) := sin_encl2 _ (3175/2048) (iadd (9996592519/10000000000) (4999523413/5000000000) (imul_nn (9997741209/10000000000) (1249737267/1250000000) pt135.2 hd26.1 (by norm_num)) (imul_px (-114869/1000000000) (114869/1000000000) pt135.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (148999407/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (130517903/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9996592519/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4999523413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (25403747/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (45075591/10000000000) := imul_nn (25403747/10000000000) (45075591/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (426093833/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (172663263/1000000000) := imul_nn (426093833/2500000000) (172663263/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (834348193/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4072339039/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1661097883/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2390124127/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-117318361/625000000) (-152529279/1000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (11605785941/5000000000) (16703297267/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (330248711/5000000000) (585982683/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (2749371941/1250000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (3305326711/1000000000) := iadd (2749371941/1250000000) (3305326711/1000000000) (iadd (10667239053/5000000000) (1992581359/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46635501147/10000000000) (11383758487/2000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-13771223/125000000) (-759173641/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (5539219829/1250000000) (2244622419/500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (312778301/1250000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (13706731643/10000000000) := isub (312778301/1250000000) (13706731643/10000000000) (isub (11848668697/2500000000) (2320819611/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-20777031/10000000000) (-5805153/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (2977039383/1250000000) (1206651059/500000000) hT hi26 (by norm_num)
  have hY := iadd (23795538033/10000000000) (12060705437/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (44372829/1250000000) (630018323/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-24870929/312500000) (-194738197/2500000000) hM hi26 (by norm_num)
  have hYI := isub (56696771/500000000) (1425888051/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-195604810849/1000000000) (-1955087823867/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5458450317/5000000000) (12011423111/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-2204250613/2500000000) (-1241663911/2500000000) hw hr26 (by norm_num)
  have g2 := imul_nn (930324807/5000000000) (518482877/2500000000) hwi hi26 (by norm_num)
  have hZ := iadd (-3478176419/5000000000) (-361590517/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (13866509/5000000000) (270711/50000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-337737648997/10000000000) (-333220345889/10000000000) hw hi26 (by norm_num)
  have hZI := isub (333248078907/10000000000) (337791791197/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1238996761/1250000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (21146226543/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2857385199/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (14222429931/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1238996761/1250000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2857385199/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (69/128) (139/256) (114499/8192) (2897085/16777216) (1238996761/1250000000) (2857385199/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

end RB2_H_c64
end EM

#print axioms EM.RB2_H_c64.tile0
#print axioms EM.RB2_H_c64.tile1
#print axioms EM.RB2_H_c64.tile2
#print axioms EM.RB2_H_c64.tile3
#print axioms EM.RB2_H_c64.tile4
#print axioms EM.RB2_H_c64.tile5
#print axioms EM.RB2_H_c64.tile6
#print axioms EM.RB2_H_c64.tile7
#print axioms EM.RB2_H_c64.tile8
#print axioms EM.RB2_H_c64.tile9
