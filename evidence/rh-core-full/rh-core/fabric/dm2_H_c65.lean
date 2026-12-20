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
namespace RB2_H_c65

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

theorem pt0 : ((-2412955471/2500000000) ≤ Real.cos (109/32) ∧ Real.cos (109/32) ≤ (-9651821883/10000000000)) ∧ ((-653946401/2500000000) ≤ Real.sin (109/32) ∧ Real.sin (109/32) ≤ (-2615785603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (139/256) 139 256 (11515159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 138 256 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-75120551/80000000) ≤ Real.cos (5715/2048) ∧ Real.cos (5715/2048) ≤ (-4695034437/5000000000)) ∧ ((859745839/2500000000) ≤ Real.sin (5715/2048) ∧ Real.sin (5715/2048) ≤ (3438983357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (139/256) 139 256 (2309925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 138 256 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (139/256) 139 256 (3951755/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 138 256 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (139/256) 139 256 (3500829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 138 256 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9962691541/10000000000) ≤ Real.cos (12691/2048) ∧ Real.cos (12691/2048) ≤ (4981345771/5000000000)) ∧ ((-172600957/2000000000) ≤ Real.sin (12691/2048) ∧ Real.sin (12691/2048) ≤ (-53937799/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (139/256) 139 256 (1585433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 138 256 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1193213727/2500000000) ≤ Real.cos (1059/512) ∧ Real.cos (1059/512) ≤ (-4772854907/10000000000)) ∧ ((8787482917/10000000000) ≤ Real.sin (1059/512) ∧ Real.sin (1059/512) ≤ (4393741459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (139/256) 139 256 (2916271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 138 256 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (139/256) 139 256 (5424629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 138 256 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((238682229/312500000) ≤ Real.cos (11431/2048) ∧ Real.cos (11431/2048) ≤ (7637831329/10000000000)) ∧ ((-1613682369/2500000000) ≤ Real.sin (11431/2048) ∧ Real.sin (11431/2048) ≤ (-258189179/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (139/256) 139 256 (5088571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 138 256 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((448260561/625000000) ≤ Real.cos (1579/2048) ∧ Real.cos (1579/2048) ≤ (7172168977/10000000000)) ∧ ((3484249997/5000000000) ≤ Real.sin (1579/2048) ∧ Real.sin (1579/2048) ≤ (1393699999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (139/256) 139 256 (4805637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 138 256 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (139/256) 139 256 (1140817/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 138 256 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (139/256) 139 256 (1088173/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 138 256 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1352500301/5000000000) ≤ Real.cos (4545/1024) ∧ Real.cos (4545/1024) ≤ (-2705000601/10000000000)) ∧ ((-481359979/500000000) ≤ Real.sin (4545/1024) ∧ Real.sin (4545/1024) ≤ (-9627199579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (139/256) 139 256 (4167573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 138 256 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6901759091/10000000000) ≤ Real.cos (11211/2048) ∧ Real.cos (11211/2048) ≤ (1725439773/2500000000)) ∧ ((-361820817/500000000) ≤ Real.sin (11211/2048) ∧ Real.sin (11211/2048) ≤ (-7236416339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (139/256) 139 256 (2001603/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 138 256 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (139/256) 139 256 (241001/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 138 256 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((981898703/2000000000) ≤ Real.cos (1083/1024) ∧ Real.cos (1083/1024) ≤ (1227373379/2500000000)) ∧ ((2177970291/2500000000) ≤ Real.sin (1083/1024) ∧ Real.sin (1083/1024) ≤ (1742376233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (139/256) 139 256 (116351/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 138 256 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (139/256) 139 256 (900667/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 138 256 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (139/256) 139 256 (109143/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 138 256 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (139/256) 139 256 (3391535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 138 256 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2551919559/5000000000) ≤ Real.cos (4277/1024) ∧ Real.cos (4277/1024) ≤ (-5103839117/10000000000)) ∧ ((-8599466627/10000000000) ≤ Real.sin (4277/1024) ∧ Real.sin (4277/1024) ≤ (-4299733313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (139/256) 139 256 (1649191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 138 256 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((9123393/62500000) ≤ Real.cos (9951/2048) ∧ Real.cos (9951/2048) ≤ (1459742881/10000000000)) ∧ ((-9892883843/10000000000) ≤ Real.sin (9951/2048) ∧ Real.sin (9951/2048) ≤ (-4946441921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (139/256) 139 256 (1606075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 138 256 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (139/256) 139 256 (3132031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 138 256 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (139/256) 139 256 (3057341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 138 256 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((4518670809/5000000000) ≤ Real.cos (453/1024) ∧ Real.cos (453/1024) ≤ (9037341619/10000000000)) ∧ ((2140470537/5000000000) ≤ Real.sin (453/1024) ∧ Real.sin (453/1024) ≤ (171237643/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (139/256) 139 256 (746875/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 138 256 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((264581031/500000000) ≤ Real.cos (2075/2048) ∧ Real.cos (2075/2048) ≤ (5291620621/10000000000)) ∧ ((8485207787/10000000000) ≤ Real.sin (2075/2048) ∧ Real.sin (2075/2048) ≤ (2121301947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (139/256) 139 256 (2922011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (739747/4194304) :=
  rpow_hi 25 (by norm_num) (69/128) 138 256 (739747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((19522031/2000000000) ≤ Real.cos (3197/2048) ∧ Real.cos (3197/2048) ≤ (24402539/2500000000)) ∧ ((9999523601/10000000000) ≤ Real.sin (3197/2048) ∧ Real.sin (3197/2048) ≤ (4999761801/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (139/256) 139 256 (1430221/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2897085/16777216) :=
  rpow_hi 26 (by norm_num) (69/128) 138 256 (2897085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 140 256 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((2:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2878791/4194304) :=
  rpow_hi 2 (by norm_num) (139/256) 139 256 (2878791/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9378259711/10000000000) ≤ Real.cos (1427/512) ∧ Real.cos (1427/512) ≤ (-937825971/1000000000)) ∧ ((433882271/1250000000) ≤ Real.sin (1427/512) ∧ Real.sin (1427/512) ≤ (3471058169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 140 256 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((3:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (9239705/16777216) :=
  rpow_hi 3 (by norm_num) (139/256) 139 256 (9239705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 140 256 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((4:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7903515/16777216) :=
  rpow_hi 4 (by norm_num) (139/256) 139 256 (7903515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 140 256 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7001663/16777216) :=
  rpow_hi 5 (by norm_num) (139/256) 139 256 (7001663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((248936597/250000000) ≤ Real.cos (12679/2048) ∧ Real.cos (12679/2048) ≤ (9957463881/10000000000)) ∧ ((-460682391/5000000000) ≤ Real.sin (12679/2048) ∧ Real.sin (12679/2048) ≤ (-921364781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 140 256 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((6:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (6341737/16777216) :=
  rpow_hi 6 (by norm_num) (139/256) 139 256 (6341737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 140 256 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((7:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (5832547/16777216) :=
  rpow_hi 7 (by norm_num) (139/256) 139 256 (5832547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 140 256 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((8:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2712317/8388608) :=
  rpow_hi 8 (by norm_num) (139/256) 139 256 (2712317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((3795175519/5000000000) ≤ Real.cos (1427/256) ∧ Real.cos (1427/256) ≤ (7590351039/10000000000)) ∧ ((-1302099399/2000000000) ≤ Real.sin (1427/256) ∧ Real.sin (1427/256) ≤ (-3255248497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 140 256 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((9:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (79509/262144) :=
  rpow_hi 9 (by norm_num) (139/256) 139 256 (79509/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((903298869/1250000000) ≤ Real.cos (1563/2048) ∧ Real.cos (1563/2048) ≤ (7226390953/10000000000)) ∧ ((3456127667/5000000000) ≤ Real.sin (1563/2048) ∧ Real.sin (1563/2048) ≤ (1382451067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 140 256 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((10:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2402821/8388608) :=
  rpow_hi 10 (by norm_num) (139/256) 139 256 (2402821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-312943593/625000000) ≤ Real.cos (4291/2048) ∧ Real.cos (4291/2048) ≤ (-5007097487/10000000000)) ∧ ((8656152421/10000000000) ≤ Real.sin (4291/2048) ∧ Real.sin (4291/2048) ≤ (4328076211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 140 256 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((11:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4563273/16777216) :=
  rpow_hi 11 (by norm_num) (139/256) 139 256 (4563273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-9855964747/10000000000) ≤ Real.cos (3391/1024) ∧ Real.cos (3391/1024) ≤ (-4927982373/5000000000)) ∧ ((-211392663/1250000000) ≤ Real.sin (3391/1024) ∧ Real.sin (3391/1024) ≤ (-1691141303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 140 256 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((12:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4352697/16777216) :=
  rpow_hi 12 (by norm_num) (139/256) 139 256 (4352697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 140 256 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((13:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2083789/8388608) :=
  rpow_hi 13 (by norm_num) (139/256) 139 256 (2083789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((6841454097/10000000000) ≤ Real.cos (5597/1024) ∧ Real.cos (5597/1024) ≤ (3420727049/5000000000)) ∧ ((-7293456371/10000000000) ≤ Real.sin (5597/1024) ∧ Real.sin (5597/1024) ≤ (-729345637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 140 256 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((14:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4003211/16777216) :=
  rpow_hi 14 (by norm_num) (139/256) 139 256 (4003211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((2473225837/2500000000) ≤ Real.cos (75/512) ∧ Real.cos (75/512) ≤ (9892903349/10000000000)) ∧ ((729805339/5000000000) ≤ Real.sin (75/512) ∧ Real.sin (75/512) ≤ (1459610679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 140 256 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((15:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3856021/16777216) :=
  rpow_hi 15 (by norm_num) (139/256) 139 256 (3856021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((199434887/400000000) ≤ Real.cos (537/512) ∧ Real.cos (537/512) ≤ (311617011/625000000)) ∧ ((866839539/1000000000) ≤ Real.sin (537/512) ∧ Real.sin (537/512) ≤ (8668395391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 140 256 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((16:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3723237/16777216) :=
  rpow_hi 16 (by norm_num) (139/256) 139 256 (3723237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-399372611/1250000000) ≤ Real.cos (3883/2048) ∧ Real.cos (3883/2048) ≤ (-3194980887/10000000000)) ∧ ((9475869201/10000000000) ≤ Real.sin (3883/2048) ∧ Real.sin (3883/2048) ≤ (4737934601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 140 256 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((17:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3602673/16777216) :=
  rpow_hi 17 (by norm_num) (139/256) 139 256 (3602673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 140 256 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((18:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3492581/16777216) :=
  rpow_hi 18 (by norm_num) (139/256) 139 256 (3492581/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-952758911/1000000000) ≤ Real.cos (3533/1024) ∧ Real.cos (3533/1024) ≤ (-9527589109/10000000000)) ∧ ((-3037276043/10000000000) ≤ Real.sin (3533/1024) ∧ Real.sin (3533/1024) ≤ (-1518638021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 140 256 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((19:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (847885/4194304) :=
  rpow_hi 19 (by norm_num) (139/256) 139 256 (847885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 140 256 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((20:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3298387/16777216) :=
  rpow_hi 20 (by norm_num) (139/256) 139 256 (3298387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((170383077/1250000000) ≤ Real.cos (9931/2048) ∧ Real.cos (9931/2048) ≤ (1363064617/10000000000)) ∧ ((-1238333399/1250000000) ≤ Real.sin (9931/2048) ∧ Real.sin (9931/2048) ≤ (-9906667191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (35/64) 140 256 (3174175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((21:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3212155/16777216) :=
  rpow_hi 21 (by norm_num) (139/256) 139 256 (3212155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((3539902161/5000000000) ≤ Real.cos (5631/1024) ∧ Real.cos (5631/1024) ≤ (7079804323/10000000000)) ∧ ((-3531160247/5000000000) ≤ Real.sin (5631/1024) ∧ Real.sin (5631/1024) ≤ (-7062320493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (35/64) 140 256 (3094441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((22:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (783009/4194304) :=
  rpow_hi 22 (by norm_num) (139/256) 139 256 (783009/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((4933669151/5000000000) ≤ Real.cos (6267/1024) ∧ Real.cos (6267/1024) ≤ (9867338303/10000000000)) ∧ ((-324692767/2000000000) ≤ Real.sin (6267/1024) ∧ Real.sin (6267/1024) ≤ (-811731917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (35/64) 140 256 (3020123/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((23:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (1528673/8388608) :=
  rpow_hi 23 (by norm_num) (139/256) 139 256 (1528673/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((2270190529/2500000000) ≤ Real.cos (885/2048) ∧ Real.cos (885/2048) ≤ (9080762117/10000000000)) ∧ ((4188049591/10000000000) ≤ Real.sin (885/2048) ∧ Real.sin (885/2048) ≤ (523506199/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (35/64) 140 256 (1475321/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((24:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2987505/16777216) :=
  rpow_hi 24 (by norm_num) (139/256) 139 256 (2987505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((5382463251/10000000000) ≤ Real.cos (2053/2048) ∧ Real.cos (2053/2048) ≤ (1345615813/2500000000)) ∧ ((8427875731/10000000000) ≤ Real.sin (2053/2048) ∧ Real.sin (2053/2048) ≤ (2106968933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (35/64) 140 256 (721375/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((25:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (91313/524288) :=
  rpow_hi 25 (by norm_num) (139/256) 139 256 (91313/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (35/64) 140 256 (706067/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((26:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2860447/16777216) :=
  rpow_hi 26 (by norm_num) (139/256) 139 256 (2860447/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-9403430729/10000000000) ≤ Real.cos (5723/2048) ∧ Real.cos (5723/2048) ≤ (-1175428841/1250000000)) ∧ ((425284657/1250000000) ≤ Real.sin (5723/2048) ∧ Real.sin (5723/2048) ≤ (3402277257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((1722366721/2000000000) ≤ Real.cos (273/512) ∧ Real.cos (273/512) ≤ (4305916803/5000000000)) ∧ ((5082944219/10000000000) ≤ Real.sin (273/512) ∧ Real.sin (273/512) ≤ (254147211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-8718998019/10000000000) ≤ Real.cos (3741/1024) ∧ Real.cos (3741/1024) ≤ (-4359499009/5000000000)) ∧ ((-195873729/400000000) ≤ Real.sin (3741/1024) ∧ Real.sin (3741/1024) ≤ (-612105403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((249189429/250000000) ≤ Real.cos (12703/2048) ∧ Real.cos (12703/2048) ≤ (9967577161/10000000000)) ∧ ((-402307579/5000000000) ≤ Real.sin (12703/2048) ∧ Real.sin (12703/2048) ≤ (-804615157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-2456859157/2500000000) ≤ Real.cos (6815/2048) ∧ Real.cos (6815/2048) ≤ (-9827436627/10000000000)) ∧ ((-924863413/5000000000) ≤ Real.sin (6815/2048) ∧ Real.sin (6815/2048) ≤ (-73989073/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((-2624995051/10000000000) ≤ Real.cos (9107/2048) ∧ Real.cos (9107/2048) ≤ (-52499901/200000000)) ∧ ((-9649321271/10000000000) ≤ Real.sin (9107/2048) ∧ Real.sin (9107/2048) ≤ (-964932127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((6965093017/10000000000) ≤ Real.cos (11229/2048) ∧ Real.cos (11229/2048) ≤ (3482546509/5000000000)) ∧ ((-7175477633/10000000000) ≤ Real.sin (11229/2048) ∧ Real.sin (11229/2048) ≤ (-56058419/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((986492041/1000000000) ≤ Real.cos (337/2048) ∧ Real.cos (337/2048) ≤ (9864920411/10000000000)) ∧ ((25595187/156250000) ≤ Real.sin (337/2048) ∧ Real.sin (337/2048) ≤ (1638091969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-4733226949/5000000000) ≤ Real.cos (3553/1024) ∧ Real.cos (3553/1024) ≤ (-9466453897/10000000000)) ∧ ((-3222770641/10000000000) ≤ Real.sin (3553/1024) ∧ Real.sin (3553/1024) ≤ (-40284633/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-2507697113/5000000000) ≤ Real.cos (8575/2048) ∧ Real.cos (8575/2048) ≤ (-200615769/400000000)) ∧ ((-8651347917/10000000000) ≤ Real.sin (8575/2048) ∧ Real.sin (8575/2048) ≤ (-2162836979/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((780552533/5000000000) ≤ Real.cos (2493/512) ∧ Real.cos (2493/512) ≤ (1561105067/10000000000)) ∧ ((-4938697981/5000000000) ≤ Real.sin (2493/512) ∧ Real.sin (2493/512) ≤ (-9877395961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((7223138189/10000000000) ≤ Real.cos (1413/256) ∧ Real.cos (1413/256) ≤ (722313819/1000000000)) ∧ ((-3457827161/5000000000) ≤ Real.sin (1413/256) ∧ Real.sin (1413/256) ≤ (-6915654321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((4949623669/5000000000) ≤ Real.cos (12577/2048) ∧ Real.cos (12577/2048) ≤ (9899247339/10000000000)) ∧ ((-1415945669/10000000000) ≤ Real.sin (12577/2048) ∧ Real.sin (12577/2048) ≤ (-353986417/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((4496485459/5000000000) ≤ Real.cos (927/2048) ∧ Real.cos (927/2048) ≤ (8992970919/10000000000)) ∧ ((4373382451/10000000000) ≤ Real.sin (927/2048) ∧ Real.sin (927/2048) ≤ (1093345613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((1040867487/2000000000) ≤ Real.cos (131/128) ∧ Real.cos (131/128) ≤ (1301084359/2500000000)) ∧ ((33355549/39062500) ≤ Real.sin (131/128) ∧ Real.sin (131/128) ≤ (1707804109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-1226271/1250000000) ≤ Real.cos (3219/2048) ∧ Real.cos (3219/2048) ≤ (-9810167/10000000000)) ∧ ((2499998797/2500000000) ≤ Real.sin (3219/2048) ∧ Real.sin (3219/2048) ≤ (9999995189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-4036071/8000000) ≤ Real.cos (1075/512) ∧ Real.cos (1075/512) ≤ (-5045088749/10000000000)) ∧ ((4317032531/5000000000) ≤ Real.sin (1075/512) ∧ Real.sin (1075/512) ≤ (8634065063/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (139/256) 139 256 (2802423/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((27:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2838741/16777216) :=
  rpow_hi 27 (by norm_num) (69/128) 138 256 (2838741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-861187889/1000000000) ≤ Real.cos (2671/1024) ∧ Real.cos (2671/1024) ≤ (-8611878889/10000000000)) ∧ ((5082867497/10000000000) ≤ Real.sin (2671/1024) ∧ Real.sin (2671/1024) ≤ (2541433749/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (139/256) 139 256 (686907/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((28:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2783631/16777216) :=
  rpow_hi 28 (by norm_num) (69/128) 138 256 (2783631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-2410058393/2500000000) ≤ Real.cos (6985/2048) ∧ Real.cos (6985/2048) ≤ (-9640233571/10000000000)) ∧ ((-2658175443/10000000000) ≤ Real.sin (6985/2048) ∧ Real.sin (6985/2048) ≤ (-1329087721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((-588437791/625000000) ≤ Real.cos (2865/1024) ∧ Real.cos (2865/1024) ≤ (-1883000931/2000000000)) ∧ ((842529203/2500000000) ≤ Real.sin (2865/1024) ∧ Real.sin (2865/1024) ≤ (3370116813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((429345599/500000000) ≤ Real.cos (551/1024) ∧ Real.cos (551/1024) ≤ (8586911981/10000000000)) ∧ ((1281233357/2500000000) ≤ Real.sin (551/1024) ∧ Real.sin (551/1024) ≤ (5124933429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((9972120571/10000000000) ≤ Real.cos (12715/2048) ∧ Real.cos (12715/2048) ≤ (2493030143/2500000000)) ∧ ((-186549477/2500000000) ≤ Real.sin (12715/2048) ∧ Real.sin (12715/2048) ≤ (-746197907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((-976805427/2000000000) ≤ Real.cos (2131/1024) ∧ Real.cos (2131/1024) ≤ (-2442013567/5000000000)) ∧ ((8726183527/10000000000) ≤ Real.sin (2131/1024) ∧ Real.sin (2131/1024) ≤ (1090772941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-6915686497/10000000000) ≤ Real.cos (8087/2048) ∧ Real.cos (8087/2048) ≤ (-216115203/312500000)) ∧ ((-902888423/1250000000) ≤ Real.sin (8087/2048) ∧ Real.sin (8087/2048) ≤ (-7223107383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((7728462533/10000000000) ≤ Real.cos (2865/512) ∧ Real.cos (2865/512) ≤ (3864231267/5000000000)) ∧ ((-6345933097/10000000000) ≤ Real.sin (2865/512) ∧ Real.sin (2865/512) ≤ (-793241637/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((141317423/200000000) ≤ Real.cos (805/1024) ∧ Real.cos (805/1024) ≤ (7065871151/10000000000)) ∧ ((442266291/625000000) ≤ Real.sin (805/1024) ∧ Real.sin (805/1024) ≤ (7076260657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((-1303187467/2500000000) ≤ Real.cos (1085/512) ∧ Real.cos (1085/512) ≤ (-5212749867/10000000000)) ∧ ((8533887673/10000000000) ≤ Real.sin (1085/512) ∧ Real.sin (1085/512) ≤ (4266943837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((-9811744059/10000000000) ≤ Real.cos (427/128) ∧ Real.cos (427/128) ≤ (-4905872029/5000000000)) ∧ ((-965618783/5000000000) ≤ Real.sin (427/128) ∧ Real.sin (427/128) ≤ (-386247513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-2540086269/10000000000) ≤ Real.cos (9125/2048) ∧ Real.cos (9125/2048) ≤ (-635021567/2500000000)) ∧ ((-9672019529/10000000000) ≤ Real.sin (9125/2048) ∧ Real.sin (9125/2048) ≤ (-1209002441/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((702788891/1000000000) ≤ Real.cos (11247/2048) ∧ Real.cos (11247/2048) ≤ (7027888911/10000000000)) ∧ ((-7113984641/10000000000) ≤ Real.sin (11247/2048) ∧ Real.sin (11247/2048) ≤ (-11115601/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((2462535571/2500000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (1970028457/2000000000)) ∧ ((215591373/1250000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (344946197/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((-9137206349/10000000000) ≤ Real.cos (5577/2048) ∧ Real.cos (5577/2048) ≤ (-2284301587/2500000000)) ∧ ((2031714801/5000000000) ≤ Real.sin (5577/2048) ∧ Real.sin (5577/2048) ≤ (4063429603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((-9434530637/10000000000) ≤ Real.cos (3563/1024) ∧ Real.cos (3563/1024) ≤ (-2358632659/2500000000)) ∧ ((-1657530669/5000000000) ≤ Real.sin (3563/1024) ∧ Real.sin (3563/1024) ≤ (-3315061337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt198 : ((-2465335299/5000000000) ≤ Real.cos (8595/2048) ∧ Real.cos (8595/2048) ≤ (-4930670597/10000000000)) ∧ ((-543744567/625000000) ≤ Real.sin (8595/2048) ∧ Real.sin (8595/2048) ≤ (-8699913071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((1657488039/10000000000) ≤ Real.cos (1249/256) ∧ Real.cos (1249/256) ≤ (41437201/250000000)) ∧ ((-197233601/200000000) ≤ Real.sin (1249/256) ∧ Real.sin (1249/256) ≤ (-9861680049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((7293669691/10000000000) ≤ Real.cos (11325/2048) ∧ Real.cos (11325/2048) ≤ (1823417423/2500000000)) ∧ ((-1710306669/2500000000) ≤ Real.sin (11325/2048) ∧ Real.sin (11325/2048) ≤ (-273649067/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((4956622823/5000000000) ≤ Real.cos (6299/1024) ∧ Real.cos (6299/1024) ≤ (9913245647/10000000000)) ∧ ((-82147941/625000000) ≤ Real.sin (6299/1024) ∧ Real.sin (6299/1024) ≤ (-262873411/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((4472736631/5000000000) ≤ Real.cos (949/2048) ∧ Real.cos (949/2048) ≤ (8945473263/10000000000)) ∧ ((4469732443/10000000000) ≤ Real.sin (949/2048) ∧ Real.sin (949/2048) ≤ (1117433111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((2556155583/5000000000) ≤ Real.cos (1059/1024) ∧ Real.cos (1059/1024) ≤ (5112311167/10000000000)) ∧ ((2148608191/2500000000) ≤ Real.sin (1059/1024) ∧ Real.sin (1059/1024) ≤ (1718886553/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((-5137544627/10000000000) ≤ Real.cos (2161/1024) ∧ Real.cos (2161/1024) ≤ (-2568772313/5000000000)) ∧ ((4289686329/5000000000) ≤ Real.sin (2161/1024) ∧ Real.sin (2161/1024) ≤ (8579372659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (673943/4194304) ≤ (((29:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (139/256) 139 256 (673943/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((29:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1365735/8388608) :=
  rpow_hi 29 (by norm_num) (69/128) 138 256 (1365735/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (35/64) 140 256 (2766575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((27:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (700607/4194304) :=
  rpow_hi 27 (by norm_num) (139/256) 139 256 (700607/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (35/64) 140 256 (2712095/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((28:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2747633/16777216) :=
  rpow_hi 28 (by norm_num) (139/256) 139 256 (2747633/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((-4816857581/5000000000) ≤ Real.cos (3495/1024) ∧ Real.cos (3495/1024) ≤ (-9633715161/10000000000)) ∧ ((-335212903/1250000000) ≤ Real.sin (3495/1024) ∧ Real.sin (3495/1024) ≤ (-2681703223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (137/256) 137 256 (11577685/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 136 256 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt217 : ((-9428097311/10000000000) ≤ Real.cos (2869/1024) ∧ Real.cos (2869/1024) ≤ (-942809731/1000000000)) ∧ ((416664229/1250000000) ≤ Real.sin (2869/1024) ∧ Real.sin (2869/1024) ≤ (3333313833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp218 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (137/256) 137 256 (582459/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 136 256 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((8564307457/10000000000) ≤ Real.cos (1111/2048) ∧ Real.cos (1111/2048) ≤ (4282153729/5000000000)) ∧ ((5162619273/10000000000) ≤ Real.sin (1111/2048) ∧ Real.sin (1111/2048) ≤ (2581309637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp221 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (137/256) 137 256 (7989573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 136 256 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp224 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (137/256) 137 256 (3545125/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 136 256 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((9976321617/10000000000) ≤ Real.cos (12727/2048) ∧ Real.cos (12727/2048) ≤ (4988160809/5000000000)) ∧ ((-687755039/10000000000) ≤ Real.sin (12727/2048) ∧ Real.sin (12727/2048) ≤ (-343877519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp227 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (137/256) 137 256 (6431129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 136 256 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt229 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp230 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (137/256) 137 256 (185059/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 136 256 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt232 : ((-6866148587/10000000000) ≤ Real.cos (8101/2048) ∧ Real.cos (8101/2048) ≤ (-3433074293/5000000000)) ∧ ((-7270213449/10000000000) ≤ Real.sin (8101/2048) ∧ Real.sin (8101/2048) ≤ (-908776681/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp233 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (137/256) 137 256 (5513475/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 136 256 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt235 : ((7774733827/10000000000) ≤ Real.cos (11475/2048) ∧ Real.cos (11475/2048) ≤ (1943683457/2500000000)) ∧ ((-6289158443/10000000000) ≤ Real.sin (11475/2048) ∧ Real.sin (11475/2048) ≤ (-3144579221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp236 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (137/256) 137 256 (2588337/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 136 256 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt238 : ((3505186397/5000000000) ≤ Real.cos (813/1024) ∧ Real.cos (813/1024) ≤ (1402074559/2000000000)) ∧ ((891405783/1250000000) ≤ Real.sin (813/1024) ∧ Real.sin (813/1024) ≤ (1426249253/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp239 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (137/256) 137 256 (4892867/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 136 256 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt241 : ((-1319815277/2500000000) ≤ Real.cos (1089/512) ∧ Real.cos (1089/512) ≤ (-5279261107/10000000000)) ∧ ((4246451523/5000000000) ≤ Real.sin (1089/512) ∧ Real.sin (1089/512) ≤ (8492903047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp242 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (137/256) 137 256 (581195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 136 256 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt244 : ((-1959075087/2000000000) ≤ Real.cos (6849/2048) ∧ Real.cos (6849/2048) ≤ (-4897687717/5000000000)) ∧ ((-1006307619/5000000000) ≤ Real.sin (6849/2048) ∧ Real.sin (6849/2048) ≤ (-2012615237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp245 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (137/256) 137 256 (2219009/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 136 256 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt247 : ((-2459714363/10000000000) ≤ Real.cos (4571/1024) ∧ Real.cos (4571/1024) ≤ (-1229857181/5000000000)) ∧ ((-9692770773/10000000000) ≤ Real.sin (4571/1024) ∧ Real.sin (4571/1024) ≤ (-2423192693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp248 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (137/256) 137 256 (531491/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 136 256 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt250 : ((7090141919/10000000000) ≤ Real.cos (11265/2048) ∧ Real.cos (11265/2048) ≤ (44313387/62500000)) ∧ ((-3525971057/5000000000) ≤ Real.sin (11265/2048) ∧ Real.sin (11265/2048) ≤ (-7051942113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp251 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (137/256) 137 256 (4086599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 136 256 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt253 : ((9834603263/10000000000) ≤ Real.cos (373/2048) ∧ Real.cos (373/2048) ≤ (38416419/39062500)) ∧ ((1811236771/10000000000) ≤ Real.sin (373/2048) ∧ Real.sin (373/2048) ≤ (452809193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp254 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (137/256) 137 256 (3938465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 136 256 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt256 : ((2334736223/5000000000) ≤ Real.cos (1111/1024) ∧ Real.cos (1111/1024) ≤ (4669472447/10000000000)) ∧ ((8842851749/10000000000) ≤ Real.sin (1111/1024) ∧ Real.sin (1111/1024) ≤ (35371407/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp257 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (137/256) 137 256 (475595/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 136 256 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt259 : ((-886086027/2500000000) ≤ Real.cos (3959/2048) ∧ Real.cos (3959/2048) ≤ (-3544344107/10000000000)) ∧ ((467540439/500000000) ≤ Real.sin (3959/2048) ∧ Real.sin (3959/2048) ≤ (9350808781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp260 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (137/256) 137 256 (3683301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 136 256 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt262 : ((-2294112989/2500000000) ≤ Real.cos (5597/2048) ∧ Real.cos (5597/2048) ≤ (-1835290391/2000000000)) ∧ ((993501683/2500000000) ≤ Real.sin (5597/2048) ∧ Real.sin (5597/2048) ≤ (3974006733/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp263 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (137/256) 137 256 (3572339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 136 256 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt265 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp266 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (137/256) 137 256 (433807/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 136 256 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt268 : ((-4845476749/10000000000) ≤ Real.cos (8615/2048) ∧ Real.cos (8615/2048) ≤ (-1211369187/2500000000)) ∧ ((-4373824273/5000000000) ≤ Real.sin (8615/2048) ∧ Real.sin (8615/2048) ≤ (-1749529709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp269 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (137/256) 137 256 (422061/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 136 256 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt271 : ((879259937/5000000000) ≤ Real.cos (10013/2048) ∧ Real.cos (10013/2048) ≤ (14068159/80000000)) ∧ ((-1230520773/1250000000) ≤ Real.sin (10013/2048) ∧ Real.sin (10013/2048) ≤ (-9844166183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp272 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (137/256) 137 256 (822367/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 136 256 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt274 : ((1840858581/2500000000) ≤ Real.cos (5673/1024) ∧ Real.cos (5673/1024) ≤ (294537373/400000000)) ∧ ((-6766079733/10000000000) ≤ Real.sin (5673/1024) ∧ Real.sin (5673/1024) ≤ (-1691519933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp275 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (137/256) 137 256 (1604293/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((22:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3247567/16777216) :=
  rpow_hi 22 (by norm_num) (17/32) 136 256 (3247567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt277 : ((9926201659/10000000000) ≤ Real.cos (12619/2048) ∧ Real.cos (12619/2048) ≤ (496310083/500000000)) ∧ ((-1212650249/10000000000) ≤ Real.sin (12619/2048) ∧ Real.sin (12619/2048) ≤ (-151581281/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp278 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (137/256) 137 256 (3133159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (((23:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3171775/16777216) :=
  rpow_hi 23 (by norm_num) (17/32) 136 256 (3171775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt280 : ((8899171577/10000000000) ≤ Real.cos (485/1024) ∧ Real.cos (485/1024) ≤ (4449585789/5000000000)) ∧ ((2280610951/5000000000) ≤ Real.sin (485/1024) ∧ Real.sin (485/1024) ≤ (4561221903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp281 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (137/256) 137 256 (765651/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((24:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1550433/8388608) :=
  rpow_hi 24 (by norm_num) (17/32) 136 256 (1550433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt283 : ((501969497/1000000000) ≤ Real.cos (535/512) ∧ Real.cos (535/512) ≤ (5019694971/10000000000)) ∧ ((4324426621/5000000000) ≤ Real.sin (535/512) ∧ Real.sin (535/512) ≤ (8648853243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp284 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (137/256) 137 256 (374553/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((25:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3034343/16777216) :=
  rpow_hi 25 (by norm_num) (17/32) 136 256 (3034343/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt286 : ((-14039689/625000000) ≤ Real.cos (3263/2048) ∧ Real.cos (3263/2048) ≤ (-224635023/10000000000)) ∧ ((2499369159/2500000000) ≤ Real.sin (3263/2048) ∧ Real.sin (3263/2048) ≤ (9997476637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp287 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (137/256) 137 256 (1467093/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((26:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2971773/16777216) :=
  rpow_hi 26 (by norm_num) (17/32) 136 256 (2971773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt289 : ((-5233568999/10000000000) ≤ Real.cos (4345/2048) ∧ Real.cos (4345/2048) ≤ (-2616784499/5000000000)) ∧ ((2130283953/2500000000) ≤ Real.sin (4345/2048) ∧ Real.sin (4345/2048) ≤ (8521135813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp290 : (2875519/16777216) ≤ (((27:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (137/256) 137 256 (2875519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((27:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (182049/1048576) :=
  rpow_hi 27 (by norm_num) (17/32) 136 256 (182049/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt292 : ((-872147519/1000000000) ≤ Real.cos (5387/2048) ∧ Real.cos (5387/2048) ≤ (-8721475189/10000000000)) ∧ ((30577687/62500000) ≤ Real.sin (5387/2048) ∧ Real.sin (5387/2048) ≤ (4892429921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp293 : (1377/8192) ≤ (((28:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (137/256) 137 256 (1377/8192) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((28:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (357131/2097152) :=
  rpow_hi 28 (by norm_num) (17/32) 136 256 (357131/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt295 : ((-9997899049/10000000000) ≤ Real.cos (799/256) ∧ Real.cos (799/256) ≤ (-1249737381/1250000000)) ∧ ((204974679/10000000000) ≤ Real.sin (799/256) ∧ Real.sin (799/256) ≤ (5124367/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp296 : (1383815/8388608) ≤ (((29:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (137/256) 137 256 (1383815/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (((29:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (350535/2097152) :=
  rpow_hi 29 (by norm_num) (17/32) 136 256 (350535/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt298 : ((-8988656709/10000000000) ≤ Real.cos (7363/2048) ∧ Real.cos (7363/2048) ≤ (-2247164177/2500000000)) ∧ ((-2191121321/5000000000) ≤ Real.sin (7363/2048) ∧ Real.sin (7363/2048) ≤ (-4382242641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp299 : (2717871/16777216) ≤ (((30:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (137/256) 137 256 (2717871/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((30:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1377113/8388608) :=
  rpow_hi 30 (by norm_num) (17/32) 136 256 (1377113/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt301 : ((-6120719807/10000000000) ≤ Real.cos (4151/1024) ∧ Real.cos (4151/1024) ≤ (-3060359903/5000000000)) ∧ ((-988502569/1250000000) ≤ Real.sin (4151/1024) ∧ Real.sin (4151/1024) ≤ (-7908020551/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp302 : (2670595/16777216) ≤ (((31:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (137/256) 137 256 (2670595/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (((31:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (338333/2097152) :=
  rpow_hi 31 (by norm_num) (17/32) 136 256 (338333/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt304 : ((-2127046347/10000000000) ≤ Real.cos (2303/512) ∧ Real.cos (2303/512) ≤ (-1063523173/5000000000)) ∧ ((-9771165429/10000000000) ≤ Real.sin (2303/512) ∧ Real.sin (2303/512) ≤ (-2442791357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp305 : (2625603/16777216) ≤ (((32:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (137/256) 137 256 (2625603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((32:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2661395/16777216) :=
  rpow_hi 32 (by norm_num) (17/32) 136 256 (2661395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt307 : ((268298453/1250000000) ≤ Real.cos (5047/1024) ∧ Real.cos (5047/1024) ≤ (17171101/80000000)) ∧ ((-1953387009/2000000000) ≤ Real.sin (5047/1024) ∧ Real.sin (5047/1024) ≤ (-2441733761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp308 : (40355/262144) ≤ (((33:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (137/256) 137 256 (40355/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (((33:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1309121/8388608) :=
  rpow_hi 33 (by norm_num) (17/32) 136 256 (1309121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt310 : ((-9628459089/10000000000) ≤ Real.cos (3497/1024) ∧ Real.cos (3497/1024) ≤ (-601778693/625000000)) ∧ ((-2700513947/10000000000) ≤ Real.sin (3497/1024) ∧ Real.sin (3497/1024) ≤ (-1350256973/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt311 : ((-9439435379/10000000000) ≤ Real.cos (5745/2048) ∧ Real.cos (5745/2048) ≤ (-4719717689/5000000000)) ∧ ((1650534741/5000000000) ≤ Real.sin (5745/2048) ∧ Real.sin (5745/2048) ≤ (3301069483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt312 : ((8538997361/10000000000) ≤ Real.cos (1121/2048) ∧ Real.cos (1121/2048) ≤ (4269498681/5000000000)) ∧ ((325273467/625000000) ≤ Real.sin (1121/2048) ∧ Real.sin (1121/2048) ≤ (5204375473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt313 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt314 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt315 : ((-499441221/1000000000) ≤ Real.cos (67/32) ∧ Real.cos (67/32) ≤ (-4994412209/10000000000)) ∧ ((8663477747/10000000000) ≤ Real.sin (67/32) ∧ Real.sin (67/32) ≤ (2165869437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt316 : ((-3408144911/5000000000) ≤ Real.cos (8115/2048) ∧ Real.cos (8115/2048) ≤ (-6816289821/10000000000)) ∧ ((-3658489889/5000000000) ≤ Real.sin (8115/2048) ∧ Real.sin (8115/2048) ≤ (-7316979777/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt317 : ((3910294027/5000000000) ≤ Real.cos (5745/1024) ∧ Real.cos (5745/1024) ≤ (1564117611/2000000000)) ∧ ((-6232046413/10000000000) ≤ Real.sin (5745/1024) ∧ Real.sin (5745/1024) ≤ (-1558011603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt318 : ((6957954421/10000000000) ≤ Real.cos (1641/2048) ∧ Real.cos (1641/2048) ≤ (3478977211/5000000000)) ∧ ((1436480007/2000000000) ≤ Real.sin (1641/2048) ∧ Real.sin (1641/2048) ≤ (1795600009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt319 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt320 : ((-9779353109/10000000000) ≤ Real.cos (6865/2048) ∧ Real.cos (6865/2048) ≤ (-2444838277/2500000000)) ∧ ((-208907941/1000000000) ≤ Real.sin (6865/2048) ∧ Real.sin (6865/2048) ≤ (-2089079409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt321 : ((-2379172977/10000000000) ≤ Real.cos (9159/2048) ∧ Real.cos (9159/2048) ≤ (-148698311/625000000)) ∧ ((-9712854161/10000000000) ≤ Real.sin (9159/2048) ∧ Real.sin (9159/2048) ≤ (-121410677/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt322 : ((4908688407/5000000000) ≤ Real.cos (49/256) ∧ Real.cos (49/256) ≤ (1963475363/2000000000)) ∧ ((59449891/312500000) ≤ Real.sin (49/256) ∧ Real.sin (49/256) ≤ (1902396513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt323 : ((9174469/20000000) ≤ Real.cos (2241/2048) ∧ Real.cos (2241/2048) ≤ (4587234501/10000000000)) ∧ ((8885790883/10000000000) ≤ Real.sin (2241/2048) ∧ Real.sin (2241/2048) ≤ (2221447721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt324 : ((-3630941003/10000000000) ≤ Real.cos (1989/1024) ∧ Real.cos (1989/1024) ≤ (-1815470501/5000000000)) ∧ ((2329381187/2500000000) ≤ Real.sin (1989/1024) ∧ Real.sin (1989/1024) ≤ (9317524749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt325 : ((-575807797/625000000) ≤ Real.cos (351/128) ∧ Real.cos (351/128) ≤ (-9212924751/10000000000)) ∧ ((972175959/2500000000) ≤ Real.sin (351/128) ∧ Real.sin (351/128) ≤ (3888703837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt326 : ((-9369695251/10000000000) ≤ Real.cos (7165/2048) ∧ Real.cos (7165/2048) ≤ (-37478781/40000000)) ∧ ((-873527723/2500000000) ≤ Real.sin (7165/2048) ∧ Real.sin (7165/2048) ≤ (-3494110891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt327 : ((-4759820803/10000000000) ≤ Real.cos (8635/2048) ∧ Real.cos (8635/2048) ≤ (-2379910401/5000000000)) ∧ ((-4397274893/5000000000) ≤ Real.sin (8635/2048) ∧ Real.sin (8635/2048) ≤ (-1758909957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt328 : ((1854568929/10000000000) ≤ Real.cos (10033/2048) ∧ Real.cos (10033/2048) ≤ (185456893/1000000000)) ∧ ((-9826524009/10000000000) ≤ Real.sin (10033/2048) ∧ Real.sin (10033/2048) ≤ (-1228315501/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt329 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt330 : ((4969057007/5000000000) ≤ Real.cos (395/64) ∧ Real.cos (395/64) ≤ (1987622803/2000000000)) ∧ ((-1110805941/10000000000) ≤ Real.sin (395/64) ∧ Real.sin (395/64) ≤ (-55540297/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt331 : ((1769932313/2000000000) ≤ Real.cos (31/64) ∧ Real.cos (31/64) ≤ (4424830783/5000000000)) ∧ ((931310693/2000000000) ≤ Real.sin (31/64) ∧ Real.sin (31/64) ≤ (2328276733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt332 : ((4926499533/10000000000) ≤ Real.cos (1081/1024) ∧ Real.cos (1081/1024) ≤ (2463249767/5000000000)) ∧ ((8702275699/10000000000) ≤ Real.sin (1081/1024) ∧ Real.sin (1081/1024) ≤ (87022757/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt333 : ((-166007383/5000000000) ≤ Real.cos (3285/2048) ∧ Real.cos (3285/2048) ≤ (-66402953/2000000000)) ∧ ((9994486789/10000000000) ≤ Real.sin (3285/2048) ∧ Real.sin (3285/2048) ≤ (999448679/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt334 : ((-5324800917/10000000000) ≤ Real.cos (4367/2048) ∧ Real.cos (4367/2048) ≤ (-1331200229/2500000000)) ∧ ((1058053159/1250000000) ≤ Real.sin (4367/2048) ∧ Real.sin (4367/2048) ≤ (8464425273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt335 : ((-4386763189/5000000000) ≤ Real.cos (5409/2048) ∧ Real.cos (5409/2048) ≤ (-8773526377/10000000000)) ∧ ((4798461723/10000000000) ≤ Real.sin (5409/2048) ∧ Real.sin (5409/2048) ≤ (1199615431/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt336 : ((-2499892621/2500000000) ≤ Real.cos (6415/2048) ∧ Real.cos (6415/2048) ≤ (-9999570483/10000000000)) ∧ ((92683021/10000000000) ≤ Real.sin (6415/2048) ∧ Real.sin (6415/2048) ≤ (46341511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt337 : ((-8938876271/10000000000) ≤ Real.cos (3693/1024) ∧ Real.cos (3693/1024) ≤ (-893887627/1000000000)) ∧ ((-4482911/10000000) ≤ Real.sin (3693/1024) ∧ Real.sin (3693/1024) ≤ (-4482910999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt338 : ((-6027629541/10000000000) ≤ Real.cos (4163/1024) ∧ Real.cos (4163/1024) ≤ (-301381477/500000000)) ∧ ((-7979203101/10000000000) ≤ Real.sin (4163/1024) ∧ Real.sin (4163/1024) ≤ (-79792031/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt339 : ((-252147469/1250000000) ≤ Real.cos (9235/2048) ∧ Real.cos (9235/2048) ≤ (-2017179751/10000000000)) ∧ ((-391777459/400000000) ≤ Real.sin (9235/2048) ∧ Real.sin (9235/2048) ≤ (-4897218237/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt340 : ((2255937223/10000000000) ≤ Real.cos (10117/2048) ∧ Real.cos (10117/2048) ≤ (281992153/1250000000)) ∧ ((-97422147/100000000) ≤ Real.sin (10117/2048) ∧ Real.sin (10117/2048) ≤ (-9742214699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt341 : ((6016148283/10000000000) ≤ Real.cos (10973/2048) ∧ Real.cos (10973/2048) ≤ (1504037071/2500000000)) ∧ ((-1996965821/2500000000) ≤ Real.sin (10973/2048) ∧ Real.sin (10973/2048) ≤ (-7987863283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp342 : (1270893/8388608) ≤ (((34:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (137/256) 137 256 (1270893/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp343 : (((34:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1288523/8388608) :=
  rpow_hi 34 (by norm_num) (17/32) 136 256 (1288523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt344 : ((8678183283/10000000000) ≤ Real.cos (11803/2048) ∧ Real.cos (11803/2048) ≤ (2169545821/2500000000)) ∧ ((-621102031/1250000000) ≤ Real.sin (11803/2048) ∧ Real.sin (11803/2048) ≤ (-4968816247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp345 : (625665/4194304) ≤ (((35:ℕ)):ℝ)^(-((137/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (137/256) 137 256 (625665/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp346 : (((35:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (39651/262144) :=
  rpow_hi 35 (by norm_num) (17/32) 136 256 (39651/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp347 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 138 256 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp348 : (((2:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5788845/8388608) :=
  rpow_hi 2 (by norm_num) (137/256) 137 256 (5788845/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp349 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 138 256 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp350 : (((3:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (9319349/16777216) :=
  rpow_hi 3 (by norm_num) (137/256) 137 256 (9319349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp351 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 138 256 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp352 : (((4:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3994789/8388608) :=
  rpow_hi 4 (by norm_num) (137/256) 137 256 (3994789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp353 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 138 256 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp354 : (((5:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (7090255/16777216) :=
  rpow_hi 5 (by norm_num) (137/256) 137 256 (7090255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp355 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 138 256 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp356 : (((6:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3215567/8388608) :=
  rpow_hi 6 (by norm_num) (137/256) 137 256 (3215567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 138 256 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (((7:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5921893/16777216) :=
  rpow_hi 7 (by norm_num) (137/256) 137 256 (5921893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 138 256 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (((8:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (689185/2097152) :=
  rpow_hi 8 (by norm_num) (137/256) 137 256 (689185/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 138 256 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (((9:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (5176679/16777216) :=
  rpow_hi 9 (by norm_num) (137/256) 137 256 (5176679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 138 256 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (((10:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (611609/2097152) :=
  rpow_hi 10 (by norm_num) (137/256) 137 256 (611609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 138 256 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (((11:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4649565/16777216) :=
  rpow_hi 11 (by norm_num) (137/256) 137 256 (4649565/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 138 256 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (((12:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4438023/16777216) :=
  rpow_hi 12 (by norm_num) (137/256) 137 256 (4438023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 138 256 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (((13:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (4251933/16777216) :=
  rpow_hi 13 (by norm_num) (137/256) 137 256 (4251933/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 138 256 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (((14:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1021651/4194304) :=
  rpow_hi 14 (by norm_num) (137/256) 137 256 (1021651/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 138 256 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (((15:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1969235/8388608) :=
  rpow_hi 15 (by norm_num) (137/256) 137 256 (1969235/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 138 256 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (((16:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3804765/16777216) :=
  rpow_hi 16 (by norm_num) (137/256) 137 256 (3804765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 138 256 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (((17:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (1841653/8388608) :=
  rpow_hi 17 (by norm_num) (137/256) 137 256 (1841653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 138 256 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (((18:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (446543/2097152) :=
  rpow_hi 18 (by norm_num) (137/256) 137 256 (446543/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 138 256 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (((19:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3470461/16777216) :=
  rpow_hi 19 (by norm_num) (137/256) 137 256 (3470461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 138 256 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (((20:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3376493/16777216) :=
  rpow_hi 20 (by norm_num) (137/256) 137 256 (3376493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 138 256 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (((21:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3289473/16777216) :=
  rpow_hi 21 (by norm_num) (137/256) 137 256 (3289473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (69/128) 138 256 (3170077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (((22:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3208591/16777216) :=
  rpow_hi 22 (by norm_num) (137/256) 137 256 (3208591/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (69/128) 138 256 (1547509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (((23:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (783291/4194304) :=
  rpow_hi 23 (by norm_num) (137/256) 137 256 (783291/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (69/128) 138 256 (3024819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (((24:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (3062609/16777216) :=
  rpow_hi 24 (by norm_num) (137/256) 137 256 (3062609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (69/128) 138 256 (2958983/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (((25:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2996429/16777216) :=
  rpow_hi 25 (by norm_num) (137/256) 137 256 (2996429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (69/128) 138 256 (362135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (((26:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2934191/16777216) :=
  rpow_hi 26 (by norm_num) (137/256) 137 256 (2934191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (69/128) 138 256 (177421/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (((27:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (718881/4194304) :=
  rpow_hi 27 (by norm_num) (137/256) 137 256 (718881/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (69/128) 138 256 (1391813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (((28:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2820101/16777216) :=
  rpow_hi 28 (by norm_num) (137/256) 137 256 (2820101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (69/128) 138 256 (2731465/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (((29:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (2767635/16777216) :=
  rpow_hi 29 (by norm_num) (137/256) 137 256 (2767635/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (69/128) 138 256 (167625/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp404 : (((30:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (679469/4194304) :=
  rpow_hi 30 (by norm_num) (137/256) 137 256 (679469/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp405 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (69/128) 138 256 (1317505/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp406 : (((31:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (333825/2097152) :=
  rpow_hi 31 (by norm_num) (137/256) 137 256 (333825/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp407 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (69/128) 138 256 (2590297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp408 : (((32:ℕ)):ℝ)^(-((137/256):ℝ)) ≤ (328201/2097152) :=
  rpow_hi 32 (by norm_num) (137/256) 137 256 (328201/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6645020621/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-206941677/312500000) := imul_px (-6645020621/10000000000) (-206941677/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-565411/3125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-446575347/2500000000) := imul_px (-565411/3125000) (-446575347/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3354979379/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (105558323/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-565411/3125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-446575347/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1299334423/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5167678231/10000000000) := imul_px (-1299334423/2500000000) (-5167678231/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (29435217/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (478056993/2500000000) := imul_nn (29435217/156250000) (478056993/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1842358313/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-357962379/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1164667/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (15740823/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4061810037/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4095090941/10000000000) := imul_nn (4061810037/10000000000) (4095090941/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1183551637/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (299894073/1250000000) := imul_nn (1183551637/5000000000) (299894073/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (554862931/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1152639523/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1220820981/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (19727181/78125000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-459795423/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-145757903/400000000) := imul_px (-459795423/1250000000) (-145757903/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-2047093099/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-402759113/2000000000) := imul_px (-2047093099/10000000000) (-402759113/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-72945583/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1338668529/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (394548863/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (511283603/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (94121371/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (118541139/312500000) := imul_nn (94121371/250000000) (118541139/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-68007571/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-78689609/2500000000) := imul_px (-68007571/2000000000) (-78689609/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (115297159/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2454647919/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1703469/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (196525167/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1681953821/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-329861727/2000000000) := imul_px (-1681953821/10000000000) (-329861727/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (381189801/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3083695809/10000000000) := imul_nn (381189801/1250000000) (3083695809/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (623989359/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (201334821/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (388003677/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (205013811/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2294646757/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2259485311/10000000000) := imul_px (-2294646757/10000000000) (-2259485311/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2331704361/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2296508257/10000000000) := imul_px (-2331704361/10000000000) (-2296508257/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-835328699/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1454146027/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (154465011/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (983712719/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2309044923/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2344119863/10000000000) := imul_nn (2309044923/10000000000) (2344119863/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-7934309/40000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3118133/16000000) := imul_px (-7934309/40000000) (-3118133/16000000) hp9 hs9 (by norm_num)
  have hS9 : (25535501/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (222493459/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-242250439/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-482560203/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (15989583/78125000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (32511231/156250000) := imul_nn (15989583/78125000) (32511231/156250000) hp10 hc10 (by norm_num)
  have hi10 : (6212823/31250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (126380011/625000000) := imul_nn (6212823/31250000) (126380011/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2685054149/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (148534631/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (155370233/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (105695977/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1403092431/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-685231437/5000000000) := imul_px (-1403092431/10000000000) (-685231437/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2337919831/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (237155739/1000000000) := imul_nn (2337919831/10000000000) (237155739/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (640980859/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (800114873/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (778692749/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (85712929/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-25804327/100000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2551537473/10000000000) := imul_px (-25804327/100000000) (-2551537473/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-474269119/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-55967083/1250000000) := imul_px (-474269119/10000000000) (-55967083/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-649235491/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-951307727/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2640501877/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (186298781/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-172269001/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-330834393/5000000000) := imul_px (-172269001/2500000000) (-330834393/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-302307293/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2388554629/10000000000) := imul_px (-302307293/1250000000) (-2388554629/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-993773493/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1612976513/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (222043533/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (592225867/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (819455861/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (208984079/1250000000) := imul_nn (819455861/5000000000) (208984079/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-876091809/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1719128573/10000000000) := imul_px (-876091809/5000000000) (-1719128573/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2723713/78125000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (58896119/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-306028017/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-563451353/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2268855877/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (574091491/2500000000) := imul_nn (2268855877/10000000000) (574091491/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (17299029/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (23188933/625000000) := imul_nn (17299029/500000000) (23188933/625000000) hp15 hs15 (by norm_num)
  have hS15 : (1920220613/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2355262083/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-236831901/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-377939889/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (540220387/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1110559993/10000000000) := imul_nn (540220387/5000000000) (1110559993/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1928223987/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1959580511/10000000000) := imul_nn (1928223987/10000000000) (1959580511/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3000661387/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (866455519/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (372032241/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1203700733/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-722551849/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-695242517/10000000000) := imul_px (-722551849/10000000000) (-695242517/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1012485159/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2054330603/10000000000) := imul_nn (1012485159/5000000000) (2054330603/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1139054769/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2770579559/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (6922587/25000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (407253917/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-955702739/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-940691313/5000000000) := imul_px (-955702739/5000000000) (-940691313/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (872827359/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (450606659/5000000000) := imul_nn (872827359/10000000000) (450606659/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (18335203/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (889196933/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3641862159/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2079622327/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-389050477/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-958412941/5000000000) := imul_px (-389050477/2000000000) (-958412941/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-649535259/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-155855691/2500000000) := imul_px (-649535259/10000000000) (-155855691/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-63141933/400000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1027628949/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (29923269/100000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (353582189/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1024029087/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-497345423/5000000000) := imul_px (-1024029087/10000000000) (-497345423/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-107235991/625000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1685456719/10000000000) := imul_px (-107235991/625000000) (-1685456719/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-650644353/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-404463959/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (319137761/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1850365171/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (67446133/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (73158457/2500000000) := imul_nn (67446133/2500000000) (73158457/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-383638527/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-118289201/625000000) := imul_px (-383638527/2000000000) (-118289201/625000000) hp21 hs21 (by norm_num)
  have hS21 : (-29159911/125000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1729685967/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-641641591/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-8452409/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (518923/3906250) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (679053169/5000000000) := imul_nn (518923/3906250) (679053169/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1327560143/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-648976747/5000000000) := imul_px (-1327560143/10000000000) (-648976747/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-20087/200000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-371579629/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-984600867/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1340215539/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (179969777/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1824927151/10000000000) := imul_nn (179969777/1000000000) (1824927151/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-289762689/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-66697257/2500000000) := imul_px (-289762689/10000000000) (-66697257/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (79534777/1000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (726673761/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2258964423/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1607004567/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (802621039/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (408357377/2500000000) := imul_nn (802621039/5000000000) (408357377/2500000000) hp24 hc24 (by norm_num)
  have hi24 : (753837079/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (390193251/5000000000) := imul_nn (753837079/10000000000) (390193251/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (300073731/1250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (308677703/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-94070459/625000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-165323613/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (228373143/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (470746831/5000000000) := imul_nn (228373143/2500000000) (470746831/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (184093673/1250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (75082673/500000000) := imul_nn (184093673/1250000000) (75082673/500000000) hp25 hs25 (by norm_num)
  have hS25 : (165704121/500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1007067673/2500000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-809449/250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (135007079/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (7096211/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (2652321/1000000000) := imul_nn (7096211/10000000000) (2652321/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (852377583/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1726809333/10000000000) := imul_nn (852377583/5000000000) (1726809333/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3321178631/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2027396951/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (836188603/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (300230591/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-373801313/2000000000) (-1517882421/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (11687348493/5000000000) (1343133151/400000000) hT hI26 (by norm_num)
  have e3 := icmul (92250743/5000000000) (34480173/500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (21690191907/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (16375024907/5000000000) := iadd (21690191907/10000000000) (16375024907/5000000000) (iadd (21505690421/10000000000) (16030223177/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46419876961/10000000000) (11337385899/2000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-221420061/2000000000) (-191082161/2500000000) hM hI26 (by norm_num)
  have f3 := icmul (11080908579/2500000000) (22448521329/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (2287162947/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (3367598871/2500000000) := isub (2287162947/10000000000) (3367598871/2500000000) (isub (9436841121/2000000000) (288970149/50000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-12225543/10000000000) (-324319/1000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (1489202589/625000000) (24141182333/10000000000) hT hi26 (by norm_num)
  have hY := iadd (23815015881/10000000000) (24137939143/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19836647/2000000000) (185400217/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-795951177/10000000000) (-48695399/625000000) hM hi26 (by norm_num)
  have hYI := isub (878309619/10000000000) (1166751611/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956969547869/10000000000) (-489002261497/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2183895111/2000000000) (3003563881/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-5190511429/10000000000) (-138802529/1000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (465375809/2500000000) (2074632857/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-3329008193/10000000000) (686607567/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (774869/1000000000) (31865663/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-168965663983/5000000000) (-333451652589/10000000000) hw hi26 (by norm_num)
  have hZI := isub (333459401279/10000000000) (337963193629/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2402638109/2500000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (1042237127/500000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2772567273/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (352861401/250000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2402638109/2500000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2772567273/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (69/128) (139/256) (57263/4096) (2897085/16777216) (2402638109/2500000000) (2772567273/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-53048931/80000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1321775997/2000000000) := imul_px (-53048931/80000000) (-1321775997/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-893606773/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1766364717/10000000000) := imul_px (-893606773/5000000000) (-1766364717/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (26951069/80000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (678224003/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-893606773/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1766364717/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-646058813/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-80299703/156250000) := imul_px (-646058813/1250000000) (-80299703/156250000) hp3 hc3 (by norm_num)
  have hi3 : (946885503/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (60040849/312500000) := imul_nn (946885503/5000000000) (60040849/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-1799586879/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1748060977/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5327873/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (154942451/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2025063567/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2041737723/5000000000) := imul_nn (2025063567/5000000000) (2041737723/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2336258371/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (296070037/1250000000) := imul_nn (2336258371/10000000000) (296070037/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (450108051/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2335414469/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2442815831/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2523502747/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-733241601/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3631781869/10000000000) := imul_px (-733241601/2000000000) (-3631781869/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2014906759/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-396278557/2000000000) := imul_px (-2014906759/10000000000) (-396278557/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-5662671/40000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-6481837/50000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (26744317/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (271054981/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt87.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3736550943/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1882483377/5000000000) := imul_nn (3736550943/10000000000) (1882483377/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-359895993/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-83575077/2500000000) := imul_px (-359895993/10000000000) (-83575077/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2320883193/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1234299677/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (68013079/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (103904827/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1650028303/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1617307321/10000000000) := imul_px (-1650028303/10000000000) (-1617307321/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3036772943/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3070860519/10000000000) := imul_nn (3036772943/10000000000) (3070860519/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (67085489/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (851292033/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1552393011/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3278670173/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2291768051/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-564199247/2500000000) := imul_px (-2291768051/10000000000) (-564199247/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2297380429/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2262404309/10000000000) := imul_px (-2297380429/10000000000) (-2262404309/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1620913161/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-281100991/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (807405593/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (127033233/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt96.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt96.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2275132443/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2309586633/10000000000) := imul_nn (2275132443/10000000000) (2309586633/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-79331733/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-487298127/2500000000) := imul_px (-79331733/400000000) (-487298127/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (327109641/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (452040839/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-293971933/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-233231661/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt99.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2043585313/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2077766503/10000000000) := imul_nn (2043585313/10000000000) (2077766503/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1954057729/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1988142663/10000000000) := imul_nn (1954057729/10000000000) (1988142663/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (539560919/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2981848181/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (778169997/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1055216019/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1371490609/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-669836337/5000000000) := imul_px (-1371490609/10000000000) (-669836337/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (4653867/20000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2359958889/10000000000) := imul_nn (4653867/20000000) (2359958889/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (663156993/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1642175507/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3105103497/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (853793727/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt105.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt105.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-511783851/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2530454233/10000000000) := imul_px (-511783851/2000000000) (-2530454233/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-224849063/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-211833777/5000000000) := imul_px (-224849063/5000000000) (-211833777/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1232605269/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-444139363/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2655405371/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1495753677/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt108.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt108.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-351188049/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-674363071/10000000000) := imul_px (-351188049/5000000000) (-674363071/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-238887949/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2358947809/10000000000) := imul_px (-238887949/1000000000) (-2358947809/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1934981367/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1562641797/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (266525881/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (126511909/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1607870689/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (410081893/2500000000) := imul_nn (1607870689/10000000000) (410081893/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1747690947/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1715099431/10000000000) := imul_px (-1747690947/10000000000) (-1715099431/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-163555339/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3107431/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-740582533/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-541269943/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt114.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1124130513/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1137654189/5000000000) := imul_nn (1124130513/5000000000) (1137654189/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (160753137/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (346015049/10000000000) := imul_nn (160753137/5000000000) (346015049/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (480287587/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2352994153/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-144957349/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-736524837/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt117.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt117.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt117.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt117.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1085394091/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1115723997/10000000000) := imul_nn (1085394091/10000000000) (1115723997/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (189770057/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1929028891/10000000000) := imul_nn (189770057/1000000000) (1929028891/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3006544439/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (69374363/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (369020889/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (596252027/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt120.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-695904487/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-668798967/10000000000) := imul_px (-695904487/10000000000) (-668798967/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (401822477/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1019062009/5000000000) := imul_nn (401822477/2000000000) (1019062009/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (144414997/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2799919183/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2747154163/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (403828509/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt123.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1881862727/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-231488913/1250000000) := imul_px (-1881862727/10000000000) (-231488913/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (220032603/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (908710109/10000000000) := imul_nn (220032603/2500000000) (908710109/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (17151089/400000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (948007879/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (145091383/400000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4139338181/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1929034689/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-950490997/5000000000) := imul_px (-1929034689/10000000000) (-950490997/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-623456851/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-119520351/2000000000) := imul_px (-623456851/10000000000) (-119520351/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-187532183/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-190594823/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (750956931/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1770868213/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt129.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt129.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt129.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt129.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-514172851/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-499809473/5000000000) := imul_px (-514172851/5000000000) (-499809473/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-842955023/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1656109761/10000000000) := imul_px (-842955023/5000000000) (-1656109761/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1264301583/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1952593061/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (658958839/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (377125333/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt132.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt132.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt132.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt132.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (24813881/1000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (270831557/10000000000) := imul_nn (24813881/1000000000) (270831557/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1898080793/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1872931639/10000000000) := imul_px (-1898080793/10000000000) (-1872931639/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-570116089/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-52555047/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-116032623/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (6347513/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt135.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt135.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt135.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt135.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (324772881/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (332119717/2500000000) := imul_nn (324772881/2500000000) (332119717/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1325231737/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-64792509/500000000) := imul_px (-1325231737/10000000000) (-64792509/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-30667901/312500000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-88320659/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-476348713/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-641577577/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt138.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt138.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt138.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt138.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1774661151/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1799730369/10000000000) := imul_nn (1774661151/10000000000) (1799730369/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-305482811/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-141361291/5000000000) := imul_px (-305482811/10000000000) (-141361291/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (793288319/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1446447733/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2210877663/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-195734717/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt141.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt141.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt141.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt141.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1592995579/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (202635773/1250000000) := imul_nn (1592995579/10000000000) (202635773/1250000000) hp24 hc24 (by norm_num)
  have hi24 : (181951771/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (754614159/10000000000) := imul_nn (181951771/2500000000) (754614159/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1193141949/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3067533917/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1483070579/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-811263577/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt144.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt144.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt144.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt144.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (917950369/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (472650383/5000000000) := imul_nn (917950369/10000000000) (472650383/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1444525693/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1472866977/10000000000) := imul_nn (1444525693/10000000000) (1472866977/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3304234267/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4012834683/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-19272443/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (3308017/50000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-458497713/2500000000) (-93576947/625000000) hM hS25 (by norm_num)
  have e2 := imul_px (-134684781/2500000000) (9247183557/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (917950369/400000000) (472650383/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (20576029249/10000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (6276494311/2000000000) := iadd (20576029249/10000000000) (6276494311/2000000000) (iadd (-296591247/1250000000) (1549990481/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46172156373/10000000000) (28043552147/5000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-302373429/10000000000) (8808109/5000000000) hM hI25 (by norm_num)
  have f3 := icmul (1444525693/400000000) (1472866977/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (933286573/1000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (10138167699/5000000000) := isub (933286573/1000000000) (10138167699/5000000000) (isub (9230908031/2000000000) (56389477723/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-432031991/10000000000) (-20797313/500000000) hM hr25 (by norm_num)
  have u2 := imul_nn (10092635811/5000000000) (20586156739/10000000000) hT hi25 (by norm_num)
  have hY := iadd (19753239631/10000000000) (20170210479/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3206775349/2500000000) (13212401417/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-168286559/2500000000) (-40909419/625000000) hM hi25 (by norm_num)
  have hYI := isub (134816521/100000000) (13885547653/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-489011187889/2500000000) (-1955084466933/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6004295349/5000000000) (13103370667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-92452530099/5000000000) (-5608345337/312500000) hw hr25 (by norm_num)
  have g2 := imul_nn (1734671779/10000000000) (385990439/2000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-183170388419/10000000000) (-177537098589/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (551164513/5000000000) (1238662633/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-288099372011/10000000000) (-141208487223/5000000000) hw hi25 (by norm_num)
  have hZI := isub (17719956467/625000000) (72334508661/2500000000) g3 g4 (by norm_num)
  have hPR2 : (9880356047/10000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (5228515353/2500000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3335156247/10000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (1812496183/1250000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9880356047/10000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3335156247/10000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (139/256) (35/64) (114499/8192) (91313/524288) (9880356047/10000000000) (3335156247/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-828381663/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6604227409/10000000000) := imul_px (-828381663/1250000000) (-6604227409/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-360884607/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1781471227/10000000000) := imul_px (-360884607/2000000000) (-1781471227/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (421618337/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3395772591/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-360884607/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1781471227/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5175081889/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5145548777/10000000000) := imul_px (-5175081889/10000000000) (-5145548777/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (375157339/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (476009879/2500000000) := imul_nn (375157339/2000000000) (476009879/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1802135193/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-874888093/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3568183/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (122568289/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (403987367/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (814595049/2000000000) := imul_nn (403987367/1000000000) (814595049/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (470863881/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (596548967/2500000000) := imul_nn (470863881/2000000000) (596548967/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2237738477/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2323199059/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (485136613/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2508764157/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3655310639/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1810555059/5000000000) := imul_px (-3655310639/10000000000) (-1810555059/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2034263721/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1000587323/5000000000) := imul_px (-2034263721/10000000000) (-1000587323/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-708786081/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1297911059/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (24463709/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (507589511/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (373859651/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3766859429/10000000000) := imul_nn (373859651/1000000000) (3766859429/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-337666213/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-78140781/2500000000) := imul_px (-337666213/10000000000) (-78140781/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (580256087/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (246894837/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (53753131/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (195026387/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1669217501/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1636819507/10000000000) := imul_px (-1669217501/10000000000) (-1636819507/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3026426413/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3060345027/10000000000) := imul_nn (3026426413/10000000000) (3060345027/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (651806847/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (832128863/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (385022443/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1627685707/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-455216631/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1120603089/5000000000) := imul_px (-455216631/2000000000) (-1120603089/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-578210241/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-227792961/1000000000) := imul_px (-578210241/2500000000) (-227792961/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-406069077/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-281815463/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (38366929/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (244360451/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2289311339/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1162043239/5000000000) := imul_nn (2289311339/10000000000) (1162043239/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-245828143/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1932177987/10000000000) := imul_px (-245828143/1250000000) (-1932177987/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (665035031/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (915009163/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-299821641/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-954736183/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1014170103/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (206208781/1000000000) := imul_nn (1014170103/5000000000) (206208781/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (985150667/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1001987129/5000000000) := imul_nn (985150667/5000000000) (1001987129/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2693375237/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2977096973/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (77101477/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (41969523/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-21718927/156250000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1357685853/10000000000) := imul_px (-21718927/156250000) (-1357685853/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (231612307/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2349447237/10000000000) := imul_nn (231612307/1000000000) (2349447237/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1303363909/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (20242639/125000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (38589223/125000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (26552229/78125000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-638876603/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-252689021/1000000000) := imul_px (-638876603/2500000000) (-252689021/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-469687807/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-443411631/10000000000) := imul_px (-469687807/10000000000) (-443411631/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1252142503/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-90747909/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2617450033/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2955273681/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-21318951/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-327536189/5000000000) := imul_px (-21318951/312500000) (-327536189/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1197174063/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-147796393/625000000) := imul_px (-1197174063/5000000000) (-147796393/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-386869787/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-390637867/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (223101907/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (590531393/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (811051497/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (82736303/500000000) := imul_nn (811051497/5000000000) (82736303/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-216776673/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1701497139/10000000000) := imul_px (-216776673/1250000000) (-1701497139/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-312245941/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (360057/39062500) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1511111477/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-555482873/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2244981799/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (454440429/2000000000) := imul_nn (2244981799/10000000000) (454440429/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (342339993/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (367118789/10000000000) := imul_nn (342339993/10000000000) (367118789/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (966367929/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2364376737/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-292192871/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-743846957/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (534401083/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (109859717/1000000000) := imul_nn (534401083/5000000000) (109859717/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (1907452979/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (969236069/5000000000) := imul_nn (1907452979/10000000000) (969236069/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (375192253/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3462973907/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (147736299/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1194625181/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-714599301/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-687590671/10000000000) := imul_px (-714599301/10000000000) (-687590671/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (80107339/400000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (507930059/2500000000) := imul_nn (80107339/400000000) (507930059/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2286938723/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (693845809/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (274136497/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3226345417/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1889946359/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-74410417/400000000) := imul_px (-1889946359/10000000000) (-74410417/400000000) hp18 hc18 (by norm_num)
  have hi18 : (215757041/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (178219101/2000000000) := imul_nn (215757041/2500000000) (178219101/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (99248091/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (915122811/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1802196567/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2058720461/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1923006667/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1894905397/10000000000) := imul_px (-1923006667/10000000000) (-1894905397/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-160526809/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-61629341/1000000000) := imul_px (-160526809/2500000000) (-61629341/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1526014303/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-489891293/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1481142949/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (437643439/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1012115571/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-983118727/10000000000) := imul_px (-1012115571/10000000000) (-983118727/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1695814583/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-416462077/2500000000) := imul_px (-1695814583/10000000000) (-416462077/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1269064937/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1962901313/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (253294263/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (458824801/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (133297529/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (144587129/5000000000) := imul_nn (133297529/5000000000) (144587129/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-189551541/1000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-187025201/1000000000) := imul_px (-189551541/1000000000) (-187025201/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-70985463/312500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-334745411/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-125808819/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-17476403/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1312499179/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1341806913/10000000000) := imul_nn (1312499179/10000000000) (1341806913/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1311627321/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1282375719/10000000000) := imul_px (-1311627321/10000000000) (-1282375719/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-959035637/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-165960071/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-242583927/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-52693141/400000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (444447367/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (450677889/2500000000) := imul_nn (444447367/2500000000) (450677889/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-286235287/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-131770659/5000000000) := imul_px (-286235287/10000000000) (-131770659/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (818753831/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (735395707/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2226906703/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1580869843/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (317087511/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (322655389/2000000000) := imul_nn (317087511/2000000000) (322655389/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (148907337/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (770758423/10000000000) := imul_nn (148907337/2000000000) (770758423/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1202095693/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3084068359/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-741185009/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-40505571/500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (180415667/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (7437839/80000000) := imul_nn (180415667/2000000000) (7437839/80000000) hp25 hc25 (by norm_num)
  have hi25 : (727173571/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (741445291/5000000000) := imul_nn (727173571/5000000000) (741445291/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3306269721/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2006899117/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-7005719/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (336389581/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2860447/16777216) := rpow_mid 26 (by norm_num) rp147 rp148 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt72.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (700647/1000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (3273473/1250000000) := imul_nn (700647/1000000000) (3273473/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (67327853/400000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (170497123/1000000000) := imul_nn (67327853/400000000) (170497123/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (3313276191/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (2019993009/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1655173449/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (297218799/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-92319993/500000000) (-750664137/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (231342413/100000000) (16620742273/5000000000) hT hI26 (by norm_num)
  have e3 := icmul (9108411/500000000) (42555149/625000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (1073500483/500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (506578729/156250000) := iadd (1073500483/500000000) (506578729/156250000) (iadd (133049009/62500000) (1983759767/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46309425121/10000000000) (56479911951/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-543353117/5000000000) (-750000469/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (875262089/200000000) (2216462599/500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (273017361/1000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (2760702747/2000000000) := isub (273017361/1000000000) (2760702747/2000000000) (isub (4705942559/1000000000) (11513323637/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2992159/2500000000) (-1587403/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (23525915041/10000000000) (5958970187/2500000000) hT hi26 (by norm_num)
  have hY := iadd (4702789281/2000000000) (11916352971/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (97928931/10000000000) (366111103/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-779225133/10000000000) (-381349167/5000000000) hM hi26 (by norm_num)
  have hYI := isub (172125453/2000000000) (286334059/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391393238187/2000000000) (-978002844527/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1201142311/1000000000) (3276615143/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-5124860791/10000000000) (-685234759/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2021758323/10000000000) (2234613821/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-775775617/2500000000) (864144303/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (8415767/10000000000) (8580729/2500000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-333657105363/10000000000) (-329234158749/10000000000) hw hi26 (by norm_num)
  have hZI := isub (82310643629/2500000000) (333691428279/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9543710847/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (5166708787/2500000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3212770153/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (1805340489/1250000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9543710847/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3212770153/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (139/256) (35/64) (57263/4096) (2860447/16777216) (9543710847/10000000000) (3212770153/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt149.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt149.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt149.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt149.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6641298653/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3309404089/5000000000) := imul_px (-6641298653/10000000000) (-3309404089/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-22768853/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-360002409/2000000000) := imul_px (-22768853/125000000) (-360002409/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3358701347/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1690595911/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-22768853/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-360002409/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt150.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt150.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt150.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt150.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5204704641/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2587530127/5000000000) := imul_px (-5204704641/10000000000) (-2587530127/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (465894993/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (189198497/1000000000) := imul_nn (465894993/2500000000) (189198497/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-923001647/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-112116777/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10517933/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3678917/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt151.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt151.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt151.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt151.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (126589533/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4085012769/10000000000) := imul_nn (126589533/312500000) (4085012769/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2384270077/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (60444699/250000000) := imul_nn (2384270077/10000000000) (60444699/250000000) hp4 hs4 (by norm_num)
  have hS4 : (1102430881/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2291144337/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2426341809/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (501952177/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt152.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt152.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt152.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt152.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3667288543/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1816552997/5000000000) := imul_px (-3667288543/10000000000) (-1816552997/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-129157159/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2033642637/10000000000) := imul_px (-129157159/625000000) (-2033642637/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1462426781/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1341961657/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (71965453/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (59514781/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt153.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt153.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt153.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt153.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1883391573/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (474386819/1250000000) := imul_nn (1883391573/5000000000) (474386819/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-158821853/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-292854351/10000000000) := imul_px (-158821853/5000000000) (-292854351/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (460871273/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (490626579/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (42183559/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (183263897/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt154.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt154.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt154.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt154.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-212668607/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1668776797/10000000000) := imul_px (-212668607/1250000000) (-1668776797/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (759725839/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (48016291/156250000) := imul_nn (759725839/2500000000) (48016291/156250000) hp7 hs7 (by norm_num)
  have hS7 : (603007509/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (392178049/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (616217383/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3256306521/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt155.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt155.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt155.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt155.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-113936197/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-560916127/2500000000) := imul_px (-113936197/500000000) (-560916127/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2347180411/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1156027241/5000000000) := imul_px (-2347180411/10000000000) (-1156027241/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1675716431/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-145930841/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (91738313/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (944252039/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt156.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt156.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt156.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt156.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2322466109/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (589367571/2500000000) := imul_nn (2322466109/10000000000) (589367571/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-245946531/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1932938431/10000000000) := imul_px (-245946531/1250000000) (-1932938431/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (323374839/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (449080937/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-77104109/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-123585799/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt157.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt157.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt157.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt157.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2031635981/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (258283759/1250000000) := imul_nn (2031635981/10000000000) (258283759/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (2002850277/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2037455837/10000000000) := imul_nn (2002850277/10000000000) (2037455837/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2678385659/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1482215973/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (769184533/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (209753889/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-711288563/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-277994647/2000000000) := imul_px (-711288563/5000000000) (-277994647/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2326334953/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (589989763/2500000000) := imul_nn (2326334953/10000000000) (589989763/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1255808533/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1574458711/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1547759743/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3408728497/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt159.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt159.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1288268691/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2547605163/10000000000) := imul_px (-1288268691/5000000000) (-2547605163/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-495354289/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-469215757/10000000000) := imul_px (-495354289/10000000000) (-469215757/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1320728849/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-243286613/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2600165197/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (146975637/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt160.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt160.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt160.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt160.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-66910427/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-641693653/10000000000) := imul_px (-66910427/1000000000) (-641693653/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-48478881/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-478822717/2000000000) := imul_px (-48478881/200000000) (-478822717/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1989833119/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-322968021/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (176221147/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (109079831/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt161.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt161.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt161.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt161.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1654247597/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (843457881/5000000000) := imul_nn (1654247597/10000000000) (843457881/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-434352117/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-340934381/2000000000) := imul_px (-434352117/2500000000) (-340934381/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-167792761/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (72075657/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1561187321/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-4637091/40000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt162.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt162.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt162.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt162.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1132797229/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1146576099/5000000000) := imul_nn (1132797229/5000000000) (1146576099/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (366246687/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (97712317/2500000000) := imul_nn (366246687/10000000000) (97712317/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (241251117/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (473045571/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-597470317/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-384211741/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt163.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt163.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt163.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt163.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1062594837/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (218448633/2000000000) := imul_nn (1062594837/10000000000) (218448633/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (96921741/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (984763331/5000000000) := imul_nn (96921741/500000000) (984763331/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2992603773/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (172873551/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (371747093/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (60055159/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt164.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt164.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt164.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt164.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-92673921/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-35709233/500000000) := imul_px (-92673921/1250000000) (-35709233/500000000) hp17 hc17 (by norm_num)
  have hi17 : (2018298527/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2047675759/10000000000) := imul_nn (2018298527/10000000000) (2047675759/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (450242481/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (68582159/250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2761792713/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3248778939/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt165.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt165.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt165.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt165.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-960009459/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-944955351/5000000000) := imul_px (-960009459/5000000000) (-944955351/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (85414691/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (88277343/1000000000) := imul_nn (85414691/1000000000) (88277343/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (331193487/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (426687829/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3615939623/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4131552369/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt166.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt166.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt166.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt166.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-969520663/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1528339/8000000) := imul_px (-969520663/5000000000) (-1528339/8000000) hp19 hc19 (by norm_num)
  have hi19 : (-668557937/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-80256857/1250000000) := imul_px (-668557937/10000000000) (-80256857/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1607847839/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-264262023/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1473690843/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3489497513/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt167.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt167.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt167.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt167.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-503218419/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-244325613/2500000000) := imul_px (-503218419/5000000000) (-244325613/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1725974707/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-67831051/400000000) := imul_px (-1725974707/10000000000) (-67831051/400000000) hp20 hs20 (by norm_num)
  have hS20 : (-2614284677/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-127146909/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1221406979/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (896860619/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt168.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt168.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt168.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt168.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (36143099/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (312319439/10000000000) := imul_nn (36143099/1250000000) (312319439/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-239412771/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1889552641/10000000000) := imul_px (-239412771/1250000000) (-1889552641/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-465027977/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-344406221/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-693895189/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-95831403/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt169.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt169.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt169.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt169.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (268347053/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1371592901/10000000000) := imul_nn (268347053/2000000000) (1371592901/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-656897153/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1284036477/10000000000) := imul_px (-656897153/5000000000) (-1284036477/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-49170231/500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-87609551/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-401537899/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-34496697/250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt170.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt170.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt170.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt170.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (112659971/625000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (456894907/2500000000) := imul_nn (112659971/625000000) (456894907/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-135459919/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-248435413/10000000000) := imul_px (-135459919/5000000000) (-248435413/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (204788729/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (92321339/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2278609333/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1628303293/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt171.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt171.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt171.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt171.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (159709473/1000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (101604843/625000000) := imul_nn (159709473/1000000000) (101604843/625000000) hp24 hc24 (by norm_num)
  have hi24 : (770013157/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (199335103/2500000000) := imul_nn (770013157/10000000000) (199335103/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (1208124823/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (96963091/312500000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-94287261/625000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-830962881/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt172.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt172.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt172.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt172.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (44911769/500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (37046239/400000000) := imul_nn (44911769/500000000) (37046239/400000000) hp25 hc25 (by norm_num)
  have hi25 : (1482202381/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1511062523/10000000000) := imul_nn (1482202381/10000000000) (1511062523/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1657242513/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4028974887/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-5278759/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (340049821/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt173.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt173.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt173.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt173.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-11355801/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (3983897/5000000000) := imul_px (-11355801/10000000000) (3983897/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (852459713/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1726805871/10000000000) := imul_nn (852459713/5000000000) (1726805871/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (132125169/400000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4036942681/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1678525631/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2406905513/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp175 rp176 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377548000511496997637/8192000000000000000) := imul_nn (23591188307243972249/512000000000000000) (377548000511496997637/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195827/1048576) (2207373/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1075/512) (5773/1048576) (by norm_num) hx27
  have hc27r : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997476907/10000000000) := cos_encl2 _ (1075/512) (isub (-509262413/1000000000) (-4997476907/10000000000) (imul_py (-4036071/8000000) (-5045012287/10000000000) pt174.1 hd27.1 (by norm_num)) (imul_px (-2376769/500000000) (2376769/500000000) pt174.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082730139/1250000000) := sin_encl2 _ (1075/512) (iadd (4303079079/5000000000) (1082730139/1250000000) (imul_nn (8633934207/10000000000) (8634065063/10000000000) pt174.2 hd27.1 (by norm_num)) (imul_nx (-27776049/10000000000) (27776049/10000000000) pt174.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4997476907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1082730139/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-861682947/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-417382843/5000000000) := imul_px (-861682947/10000000000) (-417382843/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (718775259/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (146560213/1000000000) := imul_nn (718775259/5000000000) (146560213/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (1220723139/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (640435399/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3116076149/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3872507643/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp178 rp179 h1 h2
  have hx28r : (95406013433054267927/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47714252906775405189/1024000000000000000) := imul_nn (95406013433054267927/2048000000000000000) (47714252906775405189/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (682273/262144) (685279/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (2671/1024) (1503/262144) (by norm_num) hx28
  have hc28r : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858259477/1000000000) := cos_encl2 _ (2671/1024) (isub (-432051073/500000000) (-858259477/1000000000) (imul_py (-861187889/1000000000) (-430586867/500000000) pt177.1 hd28.1 (by norm_num)) (imul_px (-2914257/1000000000) (2914257/1000000000) pt177.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (256612181/500000000) := sin_encl2 _ (2671/1024) (iadd (503340783/1000000000) (256612181/500000000) (imul_nn (317673997/625000000) (2541433749/5000000000) pt177.2 hd28.1 (by norm_num)) (imul_nx (-24688061/5000000000) (24688061/5000000000) pt177.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-432051073/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-858259477/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (503340783/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (256612181/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-143369527/1000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1405583483/10000000000) := imul_px (-143369527/1000000000) (-1405583483/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (824328201/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (425764097/5000000000) := imul_nn (824328201/10000000000) (425764097/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (31492219/312500000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (224574189/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (78808087/200000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4724035837/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-414058661/5000000000) (-230286851/5000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (6885967233/1250000000) (66058652007/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-1003586689/250000000) (-9839084381/2500000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (7058076491/5000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (26241740781/10000000000) := iadd (7058076491/5000000000) (26241740781/10000000000) (iadd (27129810271/5000000000) (13119615661/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7044292721/5000000000) (1256135111/500000000) hT hS28 (by norm_num)
  have f2 := imul_py (-2177485269/10000000000) (-72035517/400000000) hM hI28 (by norm_num)
  have f3 := icmul (5770297407/2500000000) (2980348679/1250000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-1590663213/2000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (4218997861/10000000000) := isub (-1590663213/2000000000) (4218997861/10000000000) (isub (15889473367/10000000000) (27300187489/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (80299447/1250000000) (330421957/5000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (11524293401/10000000000) (2976840491/2500000000) hT hi28 (by norm_num)
  have hY := iadd (12166688977/10000000000) (6284102939/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2004810721/1000000000) (-19650372799/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-392501277/10000000000) (-94185937/2500000000) hM hi28 (by norm_num)
  have hYI := isub (-9835681731/5000000000) (-9628935761/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-489472801127/2500000000) (-1956930485367/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2730512619/2500000000) (12017087937/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (275062916761/10000000000) (70175483977/2500000000) hw hr28 (by norm_num)
  have g2 := imul_nn (450167711/5000000000) (1023288919/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (275963252183/10000000000) (281725224827/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-861442107/5000000000) (-767592687/5000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-166719956143/10000000000) (-20164412331/1250000000) hw hi28 (by norm_num)
  have hZI := isub (79796207217/5000000000) (165184770769/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1730673849/2000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (839874569/400000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2150597119/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (7273150467/5000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1730673849/2000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2150597119/10000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (69/128) (139/256) (114553/8192) (2783631/16777216) (1730673849/2000000000) (2150597119/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt180.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt180.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt180.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt180.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-165919149/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6614460051/10000000000) := imul_px (-165919149/250000000) (-6614460051/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-367463973/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1816561959/10000000000) := imul_px (-367463973/2000000000) (-1816561959/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (84080851/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3385539949/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-367463973/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1816561959/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt181.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt181.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt181.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt181.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5210902417/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-647704763/1250000000) := imul_px (-5210902417/10000000000) (-647704763/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (230790739/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (936868929/5000000000) := imul_nn (230790739/1250000000) (936868929/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1847668377/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-359219631/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9006047/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (57175899/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt182.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt182.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt182.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt182.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1009860649/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (101822271/250000000) := imul_nn (1009860649/2500000000) (101822271/250000000) hp4 hc4 (by norm_num)
  have hi4 : (601173603/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2437029433/10000000000) := imul_nn (601173603/2500000000) (2437029433/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2191774219/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (455358537/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2413700459/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (623551333/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt183.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt183.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt183.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt183.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-11425329/31250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-226385137/625000000) := imul_px (-11425329/31250000) (-226385137/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1042938923/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2053429573/10000000000) := imul_px (-1042938923/5000000000) (-2053429573/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1464331061/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1345369507/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (327822613/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (440775759/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt184.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt184.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt184.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt184.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (942144047/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (379674819/1000000000) := imul_nn (942144047/2500000000) (379674819/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-18455573/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-270890029/10000000000) := imul_px (-18455573/625000000) (-270890029/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2304245127/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2451378683/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6506689/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (16988573/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt185.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt185.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt185.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt185.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1720952813/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1687901849/10000000000) := imul_px (-1720952813/10000000000) (-1687901849/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (302801209/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (382802457/1250000000) := imul_nn (302801209/1000000000) (382802457/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (291646157/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (381738417/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (612109107/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1616152693/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt186.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt186.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt186.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt186.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1131348161/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-111386859/500000000) := imul_px (-1131348161/5000000000) (-111386859/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2362549507/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2327489951/10000000000) := imul_px (-2362549507/10000000000) (-2327489951/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-209925501/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-732130173/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (174499007/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (180963087/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt187.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt187.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt187.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt187.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2336849927/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2371527121/10000000000) := imul_nn (2336849927/10000000000) (2371527121/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-19501687/100000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-239495083/1250000000) := imul_px (-19501687/100000000) (-239495083/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (657445919/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (36290671/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9782599/78125000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1011145229/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt188.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt188.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt188.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt188.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (100809171/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (512508049/2500000000) := imul_nn (100809171/500000000) (512508049/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (252396339/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (82120943/400000000) := imul_nn (252396339/1250000000) (82120943/400000000) hp10 hs10 (by norm_num)
  have hS10 : (2673629339/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2957298971/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (19174951/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (520939173/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt189.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt189.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt189.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt189.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1440666959/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-352101641/2500000000) := imul_px (-1440666959/10000000000) (-352101641/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (289422903/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (469759203/2000000000) := imul_nn (289422903/1250000000) (469759203/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (61648119/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1548892407/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (192648829/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3390674361/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt190.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt190.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt190.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt190.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2572484413/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-79483659/312500000) := imul_px (-2572484413/10000000000) (-79483659/312500000) hp12 hc12 (by norm_num)
  have hi12 : (-103306247/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-245268871/5000000000) := imul_px (-103306247/2000000000) (-245268871/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1339522033/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-994584681/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2565850029/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2900136619/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt191.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt191.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt191.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt191.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-648187933/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-310108703/5000000000) := imul_px (-648187933/10000000000) (-310108703/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2429642519/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-299968387/1250000000) := imul_px (-2429642519/10000000000) (-299968387/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-993854983/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1614802087/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (13620751/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (500389523/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt192.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt192.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt192.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt192.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (208681423/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (42545823/250000000) := imul_nn (208681423/1250000000) (42545823/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1722497939/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1690084679/10000000000) := imul_px (-1722497939/10000000000) (-1690084679/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-159129291/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (87030833/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1586290429/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-297423789/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt193.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt193.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt193.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt193.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1131045847/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2289826481/10000000000) := imul_nn (1131045847/5000000000) (2289826481/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (386083881/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (8221/200000) := imul_nn (386083881/10000000000) (8221/200000) hp15 hs15 (by norm_num)
  have hS15 : (242979139/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1188428657/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-300051637/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-194661289/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt194.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt194.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt194.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt194.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (130525223/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1074291777/10000000000) := imul_nn (130525223/1250000000) (1074291777/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1948227151/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (494888891/2500000000) := imul_nn (1948227151/10000000000) (494888891/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (186752181/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3451149091/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (748020603/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (150113801/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt195.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt195.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt195.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt195.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-38014127/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-366475477/5000000000) := imul_px (-38014127/500000000) (-366475477/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1005706499/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1020442299/5000000000) := imul_nn (1005706499/5000000000) (1020442299/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (556938089/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2718198137/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2759433601/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1620897503/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt196.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt196.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt196.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt196.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1927877047/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-474500099/2500000000) := imul_px (-1927877047/10000000000) (-474500099/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (418330783/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (864837907/10000000000) := imul_nn (418330783/5000000000) (864837907/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (299875309/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (820197741/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3596095167/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4106632913/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt197.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt197.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt197.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt197.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-386529531/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-951918571/5000000000) := imul_px (-386529531/2000000000) (-951918571/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-85939509/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-660626481/10000000000) := imul_px (-85939509/1250000000) (-660626481/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-816386173/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1083639401/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (581715819/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (107687701/312500000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt198.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt198.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt198.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt198.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-989447133/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-750611/7812500) := imul_px (-989447133/10000000000) (-750611/7812500) hp20 hc20 (by norm_num)
  have hi20 : (-1735443013/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1705514657/10000000000) := imul_px (-1735443013/10000000000) (-1705514657/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2622219479/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2044421481/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (586568041/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (69619671/400000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt199.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt199.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt199.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt199.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (307580997/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (331010749/10000000000) := imul_nn (307580997/10000000000) (331010749/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1912358893/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-47161077/250000000) := imul_px (-1912358893/10000000000) (-47161077/250000000) hp21 hs21 (by norm_num)
  have hS21 : (-1157319241/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-428352683/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-739222811/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-29190261/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt200.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1354889633/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1384932151/10000000000) := imul_nn (1354889633/10000000000) (1384932151/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-162486351/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-317495999/2500000000) := imul_px (-162486351/1250000000) (-317495999/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-959748849/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-328478581/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2039113619/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1415935301/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt201.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt201.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt201.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt201.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1805229041/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1830042719/10000000000) := imul_nn (1805229041/10000000000) (1830042719/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-25204633/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-230057809/10000000000) := imul_px (-25204633/1000000000) (-230057809/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (3302657/39062500) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (750782069/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2291159949/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-164599311/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt202.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt202.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt202.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt202.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1588669201/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1617082721/10000000000) := imul_nn (1588669201/10000000000) (1617082721/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (196866449/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (203603179/2500000000) := imul_nn (196866449/2500000000) (203603179/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (2434149393/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3118646859/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1503694153/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-415790197/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt203.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt203.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt203.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt203.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (882355327/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (710763/7812500) := imul_nn (882355327/10000000000) (710763/7812500) hp25 hc25 (by norm_num)
  have hi25 : (298412221/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (760313017/5000000000) := imul_nn (298412221/2000000000) (760313017/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (41456309/125000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4028423499/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-1454131/1250000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (17226141/250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt204.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt204.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt204.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt204.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-29897671/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-2613589/2500000000) := imul_px (-29897671/10000000000) (-2613589/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1704700729/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1726791753/10000000000) := imul_nn (1704700729/10000000000) (1726791753/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3286607049/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4017969143/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1693067681/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2415837393/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp175 rp176 h1 h2
  have hx27r : (47193500063910705919/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (47193500063910705919/1024000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2206965/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2161/1024) (5899/1048576) (by norm_num) hx27
  have hc27r : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5089198137/10000000000) := cos_encl2 _ (2161/1024) (isub (-5185809817/10000000000) (-5089198137/10000000000) (imul_py (-5137544627/10000000000) (-5137463327/10000000000) pt205.1 hd27.1 (by norm_num)) (imul_px (-4826519/1000000000) (4826519/1000000000) pt205.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (67252149/78125000) := sin_encl2 _ (2161/1024) (iadd (8550334481/10000000000) (67252149/78125000) (imul_nn (4289618447/5000000000) (8579372659/10000000000) pt205.2 hd27.1 (by norm_num)) (imul_nx (-28902413/10000000000) (28902413/10000000000) pt205.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5089198137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (67252149/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-175490033/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-212521641/2500000000) := imul_px (-175490033/2000000000) (-212521641/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (11425807/80000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1456538641/10000000000) := imul_nn (11425807/80000000) (1456538641/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (602289221/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3167882579/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (780323389/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1936188017/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp178 rp179 h1 h2
  have hx28r : (190857011626995888337/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (190857011626995888337/4096000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (685149/262144) (688035/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1341/512) (1443/262144) (by norm_num) hx28
  have hc28r : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159595607/2500000000) := cos_encl2 _ (1341/512) (isub (-4346725217/5000000000) (-2159595607/2500000000) (imul_py (-4332991039/5000000000) (-270807837/312500000) pt206.1 hd28.1 (by norm_num)) (imul_px (-6867089/2500000000) (6867089/2500000000) pt206.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5037768431/10000000000) := sin_encl2 _ (1341/512) (iadd (1235571789/2500000000) (5037768431/10000000000) (imul_nn (623748749/1250000000) (998013119/2000000000) pt206.2 hd28.1 (by norm_num)) (imul_nx (-11925709/2500000000) (11925709/2500000000) pt206.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2159595607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5037768431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-288478829/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-282943981/2000000000) := imul_px (-288478829/2000000000) (-282943981/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (809405241/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (835853123/10000000000) := imul_nn (809405241/10000000000) (835853123/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (966762739/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (876581337/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3930698797/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4708229157/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (673943/4194304) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1365735/8388608) := rpow_mid 29 (by norm_num) rp208 rp209 h1 h2
  have hx29r : (48216729901541523623/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (154329902479981371/3276800000000000) := imul_nn (48216729901541523623/1024000000000000000) (154329902479981371/3276800000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1627529/524288) (1633399/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6369/2048) (2935/524288) (by norm_num) hx29
  have hc29r : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9993034109/10000000000) := cos_encl2 _ (6369/2048) (isub (-9996742591/10000000000) (-9993034109/10000000000) (imul_py (-9994966657/10000000000) (-9994810043/10000000000) pt207.1 hd29.1 (by norm_num)) (imul_px (-887967/5000000000) (887967/5000000000) pt207.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (373192993/10000000000) := sin_encl2 _ (6369/2048) (iadd (261283009/10000000000) (373192993/10000000000) (imul_nn (63447103/2000000000) (317240487/10000000000) pt207.2 hd29.1 (by norm_num)) (imul_nx (-27976253/5000000000) (27976253/5000000000) pt207.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9996742591/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9993034109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (261283009/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (373192993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-813776329/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1605686041/10000000000) := imul_px (-813776329/5000000000) (-1605686041/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (41983093/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (60758917/10000000000) := imul_nn (41983093/10000000000) (60758917/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-660789919/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (147476633/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (397268189/1000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2384494037/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-67977511/10000000000) (152291427/5000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (55552078679/10000000000) (13340592127/2000000000) hT hI29 (by norm_num)
  have e3 := icmul (-23599513541/5000000000) (-46564895189/10000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (4142537043/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (204426483/100000000) := iadd (4142537043/5000000000) (204426483/100000000) (iadd (3467756323/625000000) (67007543489/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9242347281/10000000000) (206272859/1000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-2198205441/10000000000) (-181563977/1000000000) hM hI29 (by norm_num)
  have f3 := icmul (1217509697/10000000000) (1762008593/10000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-1148589513/1250000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (1521712167/5000000000) := isub (-1148589513/1250000000) (1521712167/5000000000) (isub (-7426707511/10000000000) (4260934031/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (366924349/5000000000) (375100027/5000000000) hM hr29 (by norm_num)
  have u2 := imul_nn (587071441/10000000000) (424911909/5000000000) hT hi29 (by norm_num)
  have hY := iadd (1320920139/10000000000) (25000373/156250000) u1 u2 (by norm_num)
  have v1 := imul_px (-22764280219/10000000000) (-22453143683/10000000000) hT hr29 (by norm_num)
  have v2 := imul_py (-1750379/625000000) (-3837517/2000000000) hM hi29 (by norm_num)
  have hYI := isub (-11372546317/5000000000) (-22425137619/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391762615681/2000000000) (-978926071003/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2731156349/2500000000) (240398407/200000000) hT h2s (by norm_num)
  have g1 := imul_nx (78592396369/2500000000) (318807143229/10000000000) hw hr29 (by norm_num)
  have g2 := imul_nn (11466239/2500000000) (14606347/2000000000) hwi hi29 (by norm_num)
  have hZ := iadd (4912741413/156250000) (79720043741/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-489076333/2500000000) (-35083037/200000000) hwi hr29 (by norm_num)
  have g4 := imul_py (-95212289/80000000) (-1643933771/2000000000) hw hi29 (by norm_num)
  have hZI := isub (6263363523/10000000000) (405895371/400000000) g3 g4 (by norm_num)
  have hPR2 : (8388554823/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (20698510573/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (510462719/2500000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (7222564901/5000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8388554823/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (510462719/2500000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (69/128) (139/256) (28645/2048) (1365735/8388608) (8388554823/10000000000) (510462719/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt149.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt149.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt149.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt149.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6623341399/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1320182183/2000000000) := imul_px (-6623341399/10000000000) (-1320182183/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1816583107/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1795144811/10000000000) := imul_px (-1816583107/10000000000) (-1795144811/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3376658601/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (679817817/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1816583107/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1795144811/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt150.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt150.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt150.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt150.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1295604323/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5152899187/10000000000) := imul_px (-1295604323/2500000000) (-5152899187/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1855599597/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (941941599/5000000000) := imul_nn (1855599597/10000000000) (941941599/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1805758691/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-876905051/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3901649/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (88738387/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt151.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt151.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt151.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt151.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2014493899/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (8125903/20000000) := imul_nn (2014493899/5000000000) (8125903/20000000) hp4 hc4 (by norm_num)
  have hi4 : (296424187/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (601182651/2500000000) := imul_nn (296424187/1250000000) (601182651/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2223229107/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1154570699/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1205204993/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2493468991/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt152.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt152.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt152.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt152.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-728861041/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3610336483/10000000000) := imul_px (-728861041/2000000000) (-3610336483/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2053563449/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2020897331/10000000000) := imul_px (-2053563449/10000000000) (-2020897331/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-710538049/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-260239017/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (356846537/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (23628583/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt153.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt153.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt153.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt153.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3740511367/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (942156283/2500000000) := imul_nn (3740511367/10000000000) (942156283/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-63085651/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-290811811/10000000000) := imul_px (-63085651/2000000000) (-290811811/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2319435269/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2467430047/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20709141/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (181759849/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt154.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt154.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt154.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt154.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-168846567/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1656140249/10000000000) := imul_px (-168846567/1000000000) (-1656140249/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1507945871/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3049772511/10000000000) := imul_nn (1507945871/5000000000) (3049772511/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (630969599/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (405644899/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (382163753/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (80788309/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt155.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt155.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt155.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt155.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2260289153/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-445102673/2000000000) := imul_px (-2260289153/10000000000) (-445102673/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1164095907/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2293350067/10000000000) := imul_px (-1164095907/5000000000) (-2293350067/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-814659777/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1414223567/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (72911821/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (938182293/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt156.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt156.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt156.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt156.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (92104713/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1168661401/5000000000) := imul_nn (92104713/400000000) (1168661401/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-487689231/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-479104783/2500000000) := imul_px (-487689231/2500000000) (-479104783/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (673298271/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (184619847/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-610819357/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-978236839/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt157.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt157.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt157.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt157.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (251680519/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1023884237/5000000000) := imul_nn (251680519/1250000000) (1023884237/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1984916203/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (403842449/2000000000) := imul_nn (1984916203/10000000000) (403842449/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2686742423/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2970867709/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (763277489/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (520487703/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt158.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt158.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt158.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt158.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-281862873/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-344253579/2500000000) := imul_px (-281862873/2000000000) (-344253579/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2304646199/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2337957031/10000000000) := imul_nn (2304646199/10000000000) (2337957031/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (638714029/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1593853393/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (383490461/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3378932437/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt159.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt159.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt159.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt159.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1275824361/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-504599177/2000000000) := imul_px (-1275824361/5000000000) (-504599177/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-4905693/100000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-464683241/10000000000) := imul_px (-4905693/100000000) (-464683241/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-159277583/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-232285623/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (644338597/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (728562299/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt160.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt160.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt160.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt160.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-331216901/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-4963253/78125000) := imul_px (-331216901/5000000000) (-4963253/78125000) hp13 hc13 (by norm_num)
  have hi13 : (-299972393/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-94809833/400000000) := imul_px (-299972393/1250000000) (-94809833/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-968327233/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-391109719/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (44393811/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (544003371/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt161.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt161.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt161.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt161.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (102330099/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1669614909/10000000000) := imul_nn (102330099/625000000) (1669614909/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-859794883/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1687188739/10000000000) := imul_px (-859794883/5000000000) (-1687188739/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-149686441/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (105176033/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-771007261/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-142898171/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt162.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt162.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt162.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt162.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1120877349/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (567255549/2500000000) := imul_nn (1120877349/5000000000) (567255549/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (362392849/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (48342063/1250000000) := imul_nn (362392849/10000000000) (48342063/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (242797727/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2374198229/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1179621673/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-23639027/312500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt163.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt163.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt163.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt163.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1051148467/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1080477649/10000000000) := imul_nn (1051148467/10000000000) (1080477649/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (95877691/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (38966223/200000000) := imul_nn (95877691/500000000) (38966223/200000000) hp16 hs16 (by norm_num)
  have hS16 : (2993530283/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1727337939/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (737932147/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (595931143/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt164.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt164.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt164.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt164.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-183307867/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-706324337/10000000000) := imul_px (-183307867/2500000000) (-706324337/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1996085113/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (506284659/2500000000) := imul_nn (1996085113/10000000000) (506284659/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (452059763/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2748351541/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (136700863/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1608500461/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt165.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt165.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt165.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt165.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1898463097/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-467173189/2500000000) := imul_px (-1898463097/10000000000) (-467173189/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (844557439/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (872862639/10000000000) := imul_nn (844557439/10000000000) (872862639/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (180917859/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (175931757/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3578574699/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4089863561/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt166.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt166.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt166.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt166.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1916866637/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1888576479/10000000000) := imul_px (-1916866637/10000000000) (-1888576479/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-660912373/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-634712429/10000000000) := imul_px (-660912373/10000000000) (-634712429/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1555030919/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-504458847/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1458831163/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (863787783/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt167.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt167.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt167.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt167.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-99472799/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-965932627/10000000000) := imul_px (-99472799/1000000000) (-965932627/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-852947391/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-26188247/156250000) := imul_px (-852947391/5000000000) (-26188247/156250000) hp20 hs20 (by norm_num)
  have hS20 : (-2549758909/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1974850321/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (151470943/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (444775831/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt168.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt168.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt168.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt168.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (71431609/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (308627141/10000000000) := imul_nn (71431609/2500000000) (308627141/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-946329557/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1867213783/10000000000) := imul_px (-946329557/5000000000) (-1867213783/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2264032473/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-83311159/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-68089157/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-88110459/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt169.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt169.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt169.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt169.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1325632031/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (42347863/312500000) := imul_nn (1325632031/10000000000) (42347863/312500000) hp22 hc22 (by norm_num)
  have hi22 : (-259605339/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-317156433/2500000000) := imul_px (-259605339/2000000000) (-317156433/2500000000) hp22 hs22 (by norm_num)
  have hS22 : (-469200221/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-77772891/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-395783653/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1356736191/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt170.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt170.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt170.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt170.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (445154099/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1805331743/10000000000) := imul_nn (445154099/2500000000) (1805331743/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-267621819/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-245411129/10000000000) := imul_px (-267621819/10000000000) (-245411129/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (421107977/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1494240179/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-561635021/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-40053683/250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt171.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt171.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt171.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt171.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (394347681/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (802810283/5000000000) := imul_nn (394347681/2500000000) (802810283/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (760513193/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (787503163/10000000000) := imul_nn (760513193/10000000000) (787503163/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1209803339/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (619972149/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1486026891/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-814644157/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt172.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt172.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt172.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt172.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (887011783/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (91458383/1000000000) := imul_nn (887011783/10000000000) (91458383/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (731841011/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (4663069/31250000) := imul_nn (731841011/5000000000) (4663069/31250000) hp25 hs25 (by norm_num)
  have hS25 : (3306618461/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (160577783/400000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-22344869/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (677537923/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2860447/16777216) := rpow_mid 26 (by norm_num) rp147 rp148 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt173.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt173.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt173.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt173.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-1121219/1000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (7867029/10000000000) := imul_px (-1121219/1000000000) (7867029/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (420839627/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (426241953/2500000000) := imul_nn (420839627/2500000000) (426241953/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (3295406271/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1005577901/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1661013639/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (476501147/2000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (700607/4194304) := rpow_mid 27 (by norm_num) rp210 rp211 h1 h2
  have hx27r : (23591188307243972249/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377548000511496997637/8192000000000000000) := imul_nn (23591188307243972249/512000000000000000) (377548000511496997637/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2195827/1048576) (2207373/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (1075/512) (5773/1048576) (by norm_num) hx27
  have hc27r : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997476907/10000000000) := cos_encl2 _ (1075/512) (isub (-509262413/1000000000) (-4997476907/10000000000) (imul_py (-4036071/8000000) (-5045012287/10000000000) pt174.1 hd27.1 (by norm_num)) (imul_px (-2376769/500000000) (2376769/500000000) pt174.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1082730139/1250000000) := sin_encl2 _ (1075/512) (iadd (4303079079/5000000000) (1082730139/1250000000) (imul_nn (8633934207/10000000000) (8634065063/10000000000) pt174.2 hd27.1 (by norm_num)) (imul_nx (-27776049/10000000000) (27776049/10000000000) pt174.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-509262413/1000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-4997476907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4303079079/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1082730139/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-830723/9765625) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-41204377/500000000) := imul_px (-830723/9765625) (-41204377/500000000) hp27 hc27 (by norm_num)
  have hi27 : (1419161677/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (723427119/5000000000) := imul_nn (1419161677/10000000000) (723427119/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (2444745919/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (49972251/156250000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (770043829/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3829359973/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-730844171/5000000000) (-553887747/5000000000) hM hS27 (by norm_num)
  have e2 := imul_nn (43061542753/10000000000) (10709586743/2000000000) hT hI27 (by norm_num)
  have e3 := icmul (-22429521/9765625) (-1112518179/500000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (18632024907/10000000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (30189794641/10000000000) := iadd (18632024907/10000000000) (30189794641/10000000000) (iadd (41599854411/10000000000) (52440158221/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1708904853/500000000) (11180607947/2500000000) hT hS27 (by norm_num)
  have f2 := imul_py (-218767147/1250000000) (-34892611/250000000) hM hI27 (by norm_num)
  have f3 := icmul (38317365279/10000000000) (19532532213/5000000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-1745631463/5000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (1631040737/2000000000) := isub (-1745631463/5000000000) (1631040737/2000000000) (isub (71147603/20000000) (11618142241/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (186707333/5000000000) (97194591/2500000000) hM hr27 (by norm_num)
  have u2 := imul_nn (19840199001/10000000000) (20232115909/10000000000) hT hi27 (by norm_num)
  have hY := iadd (20213613667/10000000000) (20620894273/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5947613239/5000000000) (-5760464453/5000000000) hT hr27 (by norm_num)
  have v2 := imul_py (-661257601/10000000000) (-321528817/5000000000) hM hi27 (by norm_num)
  have hYI := isub (-2813042211/2500000000) (-2171934261/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978943923787/5000000000) (-1956927128433/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12014255523/10000000000) (13109550477/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (80633963161/5000000000) (2081871957/125000000) hw hr27 (by norm_num)
  have g2 := imul_nn (1705017101/10000000000) (1896760867/10000000000) hwi hi27 (by norm_num)
  have hZ := iadd (162972943423/10000000000) (168446517427/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1115177483/10000000000) (-990079827/10000000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-14163891649/500000000) (-55543919707/2000000000) hw hi27 (by norm_num)
  have hZI := isub (69151105263/2500000000) (282287753153/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8824580681/10000000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (20602884467/10000000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1396145037/5000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (2930509321/2000000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8824580681/10000000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1396145037/5000000000)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 27 σ t (139/256) (35/64) (114553/8192) (700607/4194304) (8824580681/10000000000) (1396145037/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt180.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt180.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt180.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt180.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3309410481/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3298287273/5000000000) := imul_px (-3309410481/5000000000) (-3298287273/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1832351979/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-905824987/5000000000) := imul_px (-1832351979/10000000000) (-905824987/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1690589519/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1701712727/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1832351979/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-905824987/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt181.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt181.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt181.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt181.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5188588527/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5159448869/10000000000) := imul_px (-5188588527/10000000000) (-5159448869/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (57450607/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1865714223/10000000000) := imul_nn (57450607/312500000) (1865714223/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1807409489/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-351204683/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1213489/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (54064249/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt182.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt182.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt182.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt182.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4017627027/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4050895037/10000000000) := imul_nn (4017627027/10000000000) (4050895037/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2391707527/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1211934081/5000000000) := imul_nn (2391707527/10000000000) (1211934081/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1105108769/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1147435811/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (599443743/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2477932411/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt183.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt183.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt183.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt183.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3633192029/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3599461269/10000000000) := imul_px (-3633192029/10000000000) (-3599461269/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-10364027/50000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1020280129/5000000000) := imul_px (-10364027/50000000) (-1020280129/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1422974491/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1304589647/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (81242393/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (437372153/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt184.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt184.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt184.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt184.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3742291903/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (942566809/2500000000) := imul_nn (3742291903/10000000000) (942566809/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-4581713/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-269000681/10000000000) := imul_px (-4581713/156250000) (-269000681/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (579829353/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2465677589/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1586997/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10523217/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt185.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt185.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt185.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt185.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1707921179/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1675120479/10000000000) := imul_px (-1707921179/10000000000) (-1675120479/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3005082949/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (94975937/312500000) := imul_nn (3005082949/10000000000) (94975937/312500000) hp7 hs7 (by norm_num)
  have hS7 : (611396233/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (79055711/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3036822889/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (200475091/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt186.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt186.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt186.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt186.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2244391197/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-276214361/1250000000) := imul_px (-2244391197/10000000000) (-276214361/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-93737463/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-288582583/1250000000) := imul_px (-93737463/400000000) (-288582583/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-408248741/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-709578889/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (346693157/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (112367599/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt187.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt187.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt187.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt187.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (463375743/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1175629753/5000000000) := imul_nn (463375743/2000000000) (1175629753/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1933502111/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-94979323/500000000) := imul_px (-1933502111/10000000000) (-94979323/500000000) hp9 hs9 (by norm_num)
  have hS9 : (683883751/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (29128179/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1240115797/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-250161417/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt188.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt188.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt188.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt188.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1998129957/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2031675993/10000000000) := imul_nn (1998129957/10000000000) (2031675993/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (4002181/20000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2034640587/10000000000) := imul_nn (4002181/20000000) (2034640587/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (670503427/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2963777721/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (760974703/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1033994919/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt189.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt189.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt189.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt189.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-713617773/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-348818947/2500000000) := imul_px (-713617773/5000000000) (-348818947/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (91751863/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (581724517/2500000000) := imul_nn (91751863/400000000) (581724517/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (627389081/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1568501933/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1527385639/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3360892987/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt190.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt190.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt190.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt190.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2547634903/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1259453843/5000000000) := imul_px (-2547634903/10000000000) (-1259453843/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-255770841/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-485799261/10000000000) := imul_px (-255770841/5000000000) (-485799261/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1292856741/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-950405753/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (635807399/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1437546863/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt191.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt191.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt191.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt191.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-128345197/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1918857/31250000) := imul_px (-128345197/2000000000) (-1918857/31250000) hp13 hc13 (by norm_num)
  have hi13 : (-2405420803/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1187911587/5000000000) := imul_px (-2405420803/10000000000) (-1187911587/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-967291363/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1564439993/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (137808793/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (62408819/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt192.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt192.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt192.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt192.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1652329441/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (842189539/5000000000) := imul_nn (1652329441/10000000000) (842189539/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-852416079/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-20909389/125000000) := imul_px (-852416079/5000000000) (-20909389/125000000) hp14 hs14 (by norm_num)
  have hS14 : (-56450657/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (23987817/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-313404673/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-146685071/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt193.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt193.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt193.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt193.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (279786099/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (90629259/400000000) := imul_nn (279786099/1250000000) (90629259/400000000) hp15 hc15 (by norm_num)
  have hi15 : (191010653/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (406724671/10000000000) := imul_nn (191010653/5000000000) (406724671/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1956035507/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (14910441/62500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1185002059/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-766755897/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt194.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt194.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt194.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt194.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (516476773/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1062719631/10000000000) := imul_nn (516476773/5000000000) (1062719631/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1927240667/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (979116011/5000000000) := imul_nn (1927240667/10000000000) (979116011/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2988989053/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3448390191/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (46389913/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (9531809/80000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt195.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt195.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt195.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt195.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-751914721/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-724884089/10000000000) := imul_px (-751914721/10000000000) (-724884089/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (994637683/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2018422221/10000000000) := imul_nn (994637683/5000000000) (2018422221/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (559268583/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1361753051/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1365756987/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1604949173/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt196.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt196.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt196.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt196.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1906233003/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1876691627/10000000000) := imul_px (-1906233003/10000000000) (-1876691627/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (413634201/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (213782119/2500000000) := imul_nn (413634201/5000000000) (213782119/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (330841329/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (33872579/400000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (444847797/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2032513411/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt197.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt197.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt197.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt197.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1910546083/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-941032597/5000000000) := imul_px (-1910546083/10000000000) (-941032597/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-135930741/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-81633959/1250000000) := imul_px (-135930741/2000000000) (-81633959/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-789852377/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1035250719/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2879128671/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (68239103/200000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt198.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt198.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt198.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt198.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-488967971/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-949604451/10000000000) := imul_px (-488967971/5000000000) (-949604451/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1715252933/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-842836447/5000000000) := imul_px (-1715252933/10000000000) (-842836447/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-319705087/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-198485517/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (581937869/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (107892641/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt199.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt199.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt199.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt199.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (151972341/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (327097479/10000000000) := imul_nn (151972341/5000000000) (327097479/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-472437659/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-372828197/2000000000) := imul_px (-472437659/2500000000) (-372828197/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1126848007/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1657757691/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-362937449/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-137858729/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp136 rp137 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt200.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1338628523/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (684155387/5000000000) := imul_nn (1338628523/10000000000) (684155387/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1284290061/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-627370953/5000000000) := imul_px (-1284290061/10000000000) (-627370953/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-915067491/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-289446917/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2010164959/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-278520127/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp139 rp140 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt201.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt201.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt201.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt201.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (356650681/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1807764849/10000000000) := imul_nn (356650681/2000000000) (1807764849/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-49795613/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-227257241/10000000000) := imul_px (-49795613/2000000000) (-227257241/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (434092957/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (379579483/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-141196439/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-404964469/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp142 rp143 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt202.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt202.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt202.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt202.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (313813829/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (798565919/5000000000) := imul_nn (313813829/2000000000) (798565919/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (77775051/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (804364837/10000000000) := imul_nn (77775051/1000000000) (804364837/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2437255059/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (311544977/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-740696257/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-815493039/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp145 rp146 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt203.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt203.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt203.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt203.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (174266031/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (14037643/156250000) := imul_nn (174266031/2000000000) (14037643/156250000) hp25 hc25 (by norm_num)
  have hi25 : (36835439/250000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1501626097/10000000000) := imul_nn (36835439/250000000) (1501626097/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1654292607/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2006929461/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-3987477/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (343066529/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2860447/16777216) := rpow_mid 26 (by norm_num) rp147 rp148 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt204.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt204.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt204.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt204.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-2951957/1000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-10322147/10000000000) := imul_px (-2951957/1000000000) (-10322147/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1683142577/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (106559617/625000000) := imul_nn (1683142577/10000000000) (106559617/625000000) hp26 hs26 (by norm_num)
  have hS26 : (819766411/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (160141471/400000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1675167623/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (239108693/1000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (700607/4194304) := rpow_mid 27 (by norm_num) rp210 rp211 h1 h2
  have hx27r : (47193500063910705919/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (47193500063910705919/1024000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2206965/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2161/1024) (5899/1048576) (by norm_num) hx27
  have hc27r : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5089198137/10000000000) := cos_encl2 _ (2161/1024) (isub (-5185809817/10000000000) (-5089198137/10000000000) (imul_py (-5137544627/10000000000) (-5137463327/10000000000) pt205.1 hd27.1 (by norm_num)) (imul_px (-4826519/1000000000) (4826519/1000000000) pt205.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (67252149/78125000) := sin_encl2 _ (2161/1024) (iadd (8550334481/10000000000) (67252149/78125000) (imul_nn (4289618447/5000000000) (8579372659/10000000000) pt205.2 hd27.1 (by norm_num)) (imul_nx (-28902413/10000000000) (28902413/10000000000) pt205.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5089198137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (67252149/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-866225877/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-839212437/10000000000) := imul_px (-866225877/10000000000) (-839212437/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1409956313/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1437906689/10000000000) := imul_nn (1409956313/10000000000) (1437906689/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2412839767/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1582162169/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (96410123/312500000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3828993619/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2747633/16777216) := rpow_mid 28 (by norm_num) rp212 rp213 h1 h2
  have hx28r : (190857011626995888337/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (190857011626995888337/4096000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (685149/262144) (688035/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1341/512) (1443/262144) (by norm_num) hx28
  have hc28r : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159595607/2500000000) := cos_encl2 _ (1341/512) (isub (-4346725217/5000000000) (-2159595607/2500000000) (imul_py (-4332991039/5000000000) (-270807837/312500000) pt206.1 hd28.1 (by norm_num)) (imul_px (-6867089/2500000000) (6867089/2500000000) pt206.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5037768431/10000000000) := sin_encl2 _ (1341/512) (iadd (1235571789/2500000000) (5037768431/10000000000) (imul_nn (623748749/1250000000) (998013119/2000000000) pt206.2 hd28.1 (by norm_num)) (imul_nx (-11925709/2500000000) (11925709/2500000000) pt206.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2159595607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5037768431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1423741061/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-3491061/25000000) := imul_px (-1423741061/10000000000) (-3491061/25000000) hp28 hc28 (by norm_num)
  have hi28 : (399468907/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (165008769/2000000000) := imul_nn (399468907/5000000000) (165008769/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (494549353/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (883949969/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (15536247/40000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (581754683/1250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-807985519/10000000000) (-448185351/10000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (27156428567/5000000000) (65095167557/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-9966187427/2500000000) (-24437427/6250000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (13640121907/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (12773549503/5000000000) := iadd (13640121907/10000000000) (12773549503/5000000000) (iadd (10700974323/2000000000) (32323491103/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13831082039/10000000000) (12363645929/5000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-26588007/125000000) (-43999137/250000000) hM hI28 (by norm_num)
  have f3 := icmul (2796282349/1250000000) (1155061383/500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-7510180141/10000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (2242036813/5000000000) := isub (-7510180141/10000000000) (2242036813/5000000000) (isub (15591047519/10000000000) (13427166209/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (316377403/5000000000) (650694157/10000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (5585981653/5000000000) (2884934197/2500000000) hT hi28 (by norm_num)
  have hY := iadd (368897441/312500000) (2438086189/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19913604831/10000000000) (-3905385847/2000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-18853541/500000000) (-45252337/1250000000) hM hi28 (by norm_num)
  have hYI := isub (-3910317227/2000000000) (-3829971683/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1958809721471/10000000000) (-122365549067/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (187766999/156250000) (13112640381/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (136699390749/5000000000) (55776756623/2000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (240022649/2500000000) (270462581/2500000000) hwi hi28 (by norm_num)
  have hZ := iadd (137179436047/5000000000) (279965633439/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1866900453/10000000000) (-1678095481/10000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-161610390423/10000000000) (-2444061607/156250000) hw hi28 (by norm_num)
  have hZI := isub (30910608479/2000000000) (79966147471/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1045181337/1250000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (10238985501/5000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1262364179/5000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (3683963917/2500000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1045181337/1250000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1262364179/5000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (139/256) (35/64) (28645/2048) (2747633/16777216) (1045181337/1250000000) (1262364179/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp215 rp216 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt214.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt214.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt214.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt214.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6668604071/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1329113133/2000000000) := imul_px (-6668604071/10000000000) (-1329113133/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-932310057/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1841620693/10000000000) := imul_px (-932310057/5000000000) (-1841620693/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3331395929/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (670886867/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-932310057/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1841620693/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp218 rp219 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt217.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt217.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt217.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt217.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-657925813/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5233292063/10000000000) := imul_px (-657925813/1250000000) (-5233292063/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (920439719/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1870279751/10000000000) := imul_nn (920439719/5000000000) (1870279751/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-77280423/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1834822/9765625) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5935169/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (14329529/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp221 rp222 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt220.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt220.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt220.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt220.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4072588879/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4106494401/10000000000) := imul_nn (4072588879/10000000000) (4106494401/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2448797149/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2481640119/10000000000) := imul_nn (2448797149/10000000000) (2481640119/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4180817/19531250) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2227636673/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2425056473/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2510299177/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp224 rp225 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt223.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt223.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt223.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt223.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1845578267/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-914145917/2500000000) := imul_px (-1845578267/5000000000) (-914145917/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1066104769/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1049499579/5000000000) := imul_px (-1066104769/5000000000) (-1049499579/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-155057823/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-285789399/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (58569387/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (411300019/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp227 rp228 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt226.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt226.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt226.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt226.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (955841133/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1925918261/5000000000) := imul_nn (955841133/2500000000) (1925918261/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-277072853/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-10085051/400000000) := imul_px (-277072853/10000000000) (-10085051/400000000) hp6 hs6 (by norm_num)
  have hS6 : (1136393151/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2422889527/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7887041/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9948359/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp230 rp231 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt229.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt229.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt229.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt229.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-353429551/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-69324337/400000000) := imul_px (-353429551/2000000000) (-69324337/400000000) hp7 hc7 (by norm_num)
  have hi7 : (1531606119/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3098423157/10000000000) := imul_nn (1531606119/5000000000) (3098423157/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (505638547/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (344890551/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (38487329/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3257596901/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp233 rp234 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt232.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt232.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt232.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt232.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2283355053/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-449586493/2000000000) := imul_px (-2283355053/10000000000) (-449586493/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-241675109/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-297648691/1250000000) := imul_px (-241675109/1000000000) (-297648691/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-888858253/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1558151363/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (66223523/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (876407373/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp236 rp237 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt235.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt235.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt235.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt235.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (95672569/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2426759073/10000000000) := imul_nn (95672569/400000000) (2426759073/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1966117547/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1931761757/10000000000) := imul_px (-1966117547/10000000000) (-1931761757/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (614097719/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (86860771/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1303882317/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-65959649/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp239 rp240 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt238.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt238.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt238.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt238.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2036067961/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2071441889/10000000000) := imul_nn (2036067961/10000000000) (2071441889/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1035730681/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2106867941/10000000000) := imul_nn (1035730681/5000000000) (2106867941/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (33127071/125000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2940049599/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (153515809/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1051513557/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp242 rp243 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt241.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt241.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt241.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt241.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1486254491/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1453731993/10000000000) := imul_px (-1486254491/10000000000) (-1453731993/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (293483491/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (238168839/1000000000) := imul_nn (293483491/1250000000) (238168839/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1163911189/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (743158803/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3115446973/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3433201947/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp245 rp246 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt244.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt244.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt244.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt244.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-261868967/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-161803637/625000000) := imul_px (-261868967/1000000000) (-161803637/625000000) hp12 hc12 (by norm_num)
  have hi12 : (-68583091/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-260705553/5000000000) := imul_px (-68583091/1250000000) (-260705553/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1454778481/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-551270293/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (513356449/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2911790841/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp248 rp249 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt247.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt247.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt247.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt247.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-640378849/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-612753993/10000000000) := imul_px (-640378849/10000000000) (-612753993/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2483944603/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1226883417/5000000000) := imul_px (-2483944603/10000000000) (-1226883417/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-209515733/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1715294579/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (41418821/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (458024007/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp251 rp252 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt250.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt250.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt250.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt250.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1719428861/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1752568131/10000000000) := imul_nn (1719428861/10000000000) (1752568131/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1743208431/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-213760401/1250000000) := imul_px (-1743208431/10000000000) (-213760401/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-375728469/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2329597/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1660370789/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1252059201/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp254 rp255 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt253.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt253.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt253.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt253.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (576664947/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1167626473/5000000000) := imul_nn (576664947/2500000000) (1167626473/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (82869539/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (440663727/10000000000) := imul_nn (82869539/2000000000) (440663727/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1930931319/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1186263249/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-623011547/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-405697737/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp257 rp258 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt256.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt256.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt256.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt256.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (524692217/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (21602777/200000000) := imul_nn (524692217/5000000000) (21602777/200000000) hp16 hc16 (by norm_num)
  have hi16 : (2000326851/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (508083313/2500000000) := imul_nn (2000326851/10000000000) (508083313/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2980315753/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (863166337/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (754303757/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (610468889/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp260 rp261 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt259.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt259.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt259.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt259.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-398340223/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-768343853/10000000000) := imul_px (-398340223/5000000000) (-768343853/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2049163833/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (415898087/2000000000) := imul_nn (2049163833/10000000000) (415898087/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2183635307/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (536864299/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (280346759/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3300428213/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp263 rp264 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt262.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt262.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt262.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt262.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1980329031/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1949730159/10000000000) := imul_px (-1980329031/10000000000) (-1949730159/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (418269399/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (865523929/10000000000) := imul_nn (418269399/5000000000) (865523929/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (50826569/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (91823917/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (910001597/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2082976071/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp266 rp267 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt265.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt265.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt265.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt265.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-985445803/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-970605713/5000000000) := imul_px (-985445803/5000000000) (-970605713/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-4517787/62500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-694939377/10000000000) := imul_px (-4517787/62500000) (-694939377/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-176758533/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-120662009/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (729290117/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (694202553/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp269 rp270 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt268.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt268.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt268.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt268.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-248883137/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-60399087/625000000) := imul_px (-248883137/2500000000) (-60399087/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-1786145951/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-351123901/2000000000) := imul_px (-1786145951/10000000000) (-351123901/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1381558939/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1086502741/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1131014517/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (85769663/500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp272 rp273 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt271.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt271.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt271.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt271.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (83735033/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (358876063/10000000000) := imul_nn (83735033/2500000000) (358876063/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-977497759/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-385667629/2000000000) := imul_px (-977497759/5000000000) (-385667629/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1214088873/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1814129419/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-823981001/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-42588977/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp275 rp276 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt274.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt274.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt274.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt274.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1401338491/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1432297691/10000000000) := imul_nn (1401338491/10000000000) (1432297691/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1317281939/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1286491201/10000000000) := imul_px (-1317281939/10000000000) (-1286491201/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-205367851/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23864483/625000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-107063147/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-749718043/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp278 rp279 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt277.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt277.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt277.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt277.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1852525653/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (375552741/2000000000) := imul_nn (1852525653/10000000000) (375552741/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-59749347/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-54209051/2500000000) := imul_px (-59749347/2500000000) (-54209051/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (412843199/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1495931977/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-297532541/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-171627229/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp281 rp282 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364227215334789849701/8192000000000000000) := imul_nn (18207070394057968729/409600000000000000) (364227215334789849701/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (61371/131072) (62789/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (485/1024) (709/131072) (by norm_num) hx24
  have hc24r : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4461922163/5000000000) := cos_encl2 _ (485/1024) (isub (4437184317/5000000000) (4461922163/5000000000) (imul_nn (4449520691/5000000000) (4449585789/5000000000) pt280.1 hd24.1 (by norm_num)) (imul_px (-6168187/2500000000) (6168187/2500000000) pt280.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (921871933/2000000000) := sin_encl2 _ (485/1024) (iadd (4513017409/10000000000) (921871933/2000000000) (imul_nn (4561155171/10000000000) (4561221903/10000000000) pt280.2 hd24.1 (by norm_num)) (imul_px (-24068881/5000000000) (24068881/5000000000) pt280.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4461922163/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (921871933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (80998769/500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (824679299/5000000000) := imul_nn (80998769/500000000) (824679299/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (411915337/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (425964793/5000000000) := imul_nn (411915337/5000000000) (425964793/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1222830889/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (125811623/400000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-778214827/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-54021419/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp284 rp285 h1 h2
  have hx25r : (2305117450083063703/51200000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368905701660772829093/8192000000000000000) := imul_nn (2305117450083063703/51200000000000000) (368905701660772829093/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1090019/1048576) (1101341/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (535/512) (5661/1048576) (by norm_num) hx25
  have hc25r : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5066387971/10000000000) := cos_encl2 _ (535/512) (isub (310808051/625000000) (5066387971/10000000000) (imul_nn (627452727/1250000000) (5019694971/10000000000) pt283.1 hd25.1 (by norm_num)) (imul_px (-46693/10000000) (46693/10000000) pt283.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8675953323/10000000000) := sin_encl2 _ (535/512) (iadd (107770339/125000000) (8675953323/10000000000) (imul_nn (10810909/12500000) (8648853243/10000000000) pt283.2 hd25.1 (by norm_num)) (imul_px (-338751/125000000) (338751/125000000) pt283.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5066387971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8675953323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (177633801/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (458155837/5000000000) := imul_nn (177633801/2000000000) (458155837/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (769914699/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (313828209/2000000000) := imul_nn (769914699/5000000000) (313828209/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (3333830783/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4061602249/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-259379/156250000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (704798341/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp287 rp288 h1 h2
  have hx26r : (18665635066319656473/409600000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373400669933131019267/8192000000000000000) := imul_nn (18665635066319656473/409600000000000000) (373400669933131019267/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1664797/1048576) (1676515/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3263/2048) (5859/1048576) (by norm_num) hx26
  have hc26r : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168769837/10000000000) := cos_encl2 _ (3263/2048) (isub (-280496703/10000000000) (-168769837/10000000000) (imul_py (-14039689/625000000) (-56157879/2500000000) pt286.1 hd26.1 (by norm_num)) (imul_px (-55861679/10000000000) (55861679/10000000000) pt286.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998731803/10000000000) := sin_encl2 _ (3263/2048) (iadd (2499016351/2500000000) (9998731803/10000000000) (imul_nn (999732057/1000000000) (9997476637/10000000000) pt286.2 hd26.1 (by norm_num)) (imul_nx (-627583/5000000000) (627583/5000000000) pt286.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-168769837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9998731803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-9936959/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-3689543/1250000000) := imul_px (-9936959/2000000000) (-3689543/1250000000) hp26 hc26 (by norm_num)
  have hi26 : (218527877/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1771090103/10000000000) := imul_nn (218527877/1250000000) (1771090103/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (821036497/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (806417181/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (43290569/250000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (618972111/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2875519/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp290 rp291 h1 h2
  have hx27r : (2360231175666673367/51200000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377725975702261280003/8192000000000000000) := imul_nn (2360231175666673367/51200000000000000) (377725975702261280003/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (554687/262144) (557633/262144) hx27r (by norm_num)
  have hd27 := dtrig _ (4345/2048) (1473/262144) (by norm_num) hx27
  have hc27r : (-66018121/125000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037121139/2000000000) := cos_encl2 _ (4345/2048) (isub (-66018121/125000000) (-1037121139/2000000000) (imul_py (-5233568999/10000000000) (-654185797/1250000000) pt289.1 hd27.1 (by norm_num)) (imul_px (-47880681/10000000000) (47880681/10000000000) pt289.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1061449201/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1710108699/2000000000) := sin_encl2 _ (4345/2048) (iadd (1061449201/1250000000) (1710108699/2000000000) (imul_nn (852100129/1000000000) (8521135813/10000000000) pt289.2 hd27.1 (by norm_num)) (imul_nx (-14703841/5000000000) (14703841/5000000000) pt289.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-66018121/125000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1037121139/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1061449201/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1710108699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-916941293/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-444391599/5000000000) := imul_px (-916941293/10000000000) (-444391599/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (291082129/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (296901301/2000000000) := imul_nn (291082129/2000000000) (296901301/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (473440939/2000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3143302707/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (637406681/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3960394949/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1377/8192) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp293 rp294 h1 h2
  have hx28r : (9545099819394162041/204800000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47736745287219093891/1024000000000000000) := imul_nn (9545099819394162041/204800000000000000) (47736745287219093891/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (688031/262144) (691041/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5387/2048) (1505/262144) (by norm_num) hx28
  have hc28r : (-1749912643/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086655429/1250000000) := cos_encl2 _ (5387/2048) (isub (-1749912643/2000000000) (-1086655429/1250000000) (imul_py (-872147519/1000000000) (-8721331457/10000000000) pt292.1 hd28.1 (by norm_num)) (imul_px (-1123521/400000000) (1123521/400000000) pt292.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (242113913/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (617812619/1250000000) := sin_encl2 _ (5387/2048) (iadd (242113913/500000000) (617812619/1250000000) (imul_nn (4892349291/10000000000) (4892429921/10000000000) pt292.2 hd28.1 (by norm_num)) (imul_nx (-50071031/10000000000) (50071031/10000000000) pt292.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1749912643/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1086655429/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (242113913/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (617812619/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-744996133/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1461254419/10000000000) := imul_px (-744996133/5000000000) (-1461254419/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (203485631/2500000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (105209369/1250000000) := imul_nn (203485631/2500000000) (105209369/1250000000) hp28 hs28 (by norm_num)
  have hS28 : (877212429/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (52564009/312500000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (4000975929/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4802069901/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1383815/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp296 rp297 h1 h2
  have hx29r : (2411404726248386239/51200000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3087325385498904693/65536000000000000) := imul_nn (2411404726248386239/51200000000000000) (3087325385498904693/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1633391/524288) (1639313/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (799/256) (2961/524288) (by norm_num) hx29
  have hc29r : (-9999056677/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9996581973/10000000000) := cos_encl2 _ (799/256) (isub (-9999056677/10000000000) (-9996581973/10000000000) (imul_py (-9997899049/10000000000) (-9997739601/10000000000) pt295.1 hd29.1 (by norm_num)) (imul_px (-289407/2500000000) (289407/2500000000) pt295.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (74253341/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (16339963/625000000) := sin_encl2 _ (799/256) (iadd (74253341/5000000000) (16339963/625000000) (imul_nn (20497141/1000000000) (5124367/250000000) pt295.2 hd29.1 (by norm_num)) (imul_nx (-7058091/1250000000) (7058091/1250000000) pt295.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9999056677/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9996581973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (74253341/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (16339963/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-835661729/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-82453609/500000000) := imul_px (-835661729/5000000000) (-82453609/500000000) hp29 hc29 (by norm_num)
  have hi29 : (24498197/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (1365597/312500000) := imul_nn (24498197/10000000000) (1365597/312500000) hp29 hs29 (by norm_num)
  have hS29 : (-794111029/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (8244027/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (2012737063/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (969153801/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2717871/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp299 rp300 h1 h2
  have hx30r : (19485459799537066361/409600000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389801028320257973599/8192000000000000000) := imul_nn (19485459799537066361/409600000000000000) (389801028320257973599/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3763951/1048576) (3775761/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7363/2048) (5905/1048576) (by norm_num) hx30
  have hc30r : (-2253333769/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8963835811/10000000000) := cos_encl2 _ (7363/2048) (isub (-2253333769/2500000000) (-8963835811/10000000000) (imul_py (-8988656709/10000000000) (-4494257089/5000000000) pt298.1 hd30.1 (by norm_num)) (imul_nx (-24678367/10000000000) (24678367/10000000000) pt298.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-886572357/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-433155401/1000000000) := sin_encl2 _ (7363/2048) (iadd (-886572357/2000000000) (-433155401/1000000000) (imul_py (-2191121321/5000000000) (-4382173153/10000000000) pt298.2 hd30.1 (by norm_num)) (imul_nx (-50619143/10000000000) (50619143/10000000000) pt298.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-2253333769/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-8963835811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-886572357/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-433155401/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-147967111/1000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-726060551/5000000000) := imul_px (-147967111/1000000000) (-726060551/5000000000) hp30 hc30 (by norm_num)
  have hi30 : (-727719259/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-35085097/500000000) := imul_px (-727719259/10000000000) (-35085097/500000000) hp30 hs30 (by norm_num)
  have hS30 : (-2273782139/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-709572497/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3297754867/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (828813413/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2670595/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp302 rp303 h1 h2
  have hx31r : (19673312694489976071/409600000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12298717860766640723/256000000000000000) := imul_nn (19673312694489976071/409600000000000000) (12298717860766640723/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4244471/1048576) (4256777/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (4151/1024) (6153/1048576) (by norm_num) hx31
  have hc31r : (-6167123741/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3037105247/5000000000) := cos_encl2 _ (4151/1024) (isub (-6167123741/10000000000) (-3037105247/5000000000) (imul_py (-6120719807/10000000000) (-1530153607/2500000000) pt301.1 hd31.1 (by norm_num)) (imul_nx (-23201967/5000000000) (23201967/5000000000) pt301.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-198598417/250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3935984137/5000000000) := sin_encl2 _ (4151/1024) (iadd (-198598417/250000000) (-3935984137/5000000000) (imul_py (-988502569/1250000000) (-3953942201/5000000000) pt301.2 hd31.1 (by norm_num)) (imul_nx (-1122379/312500000) (1122379/312500000) pt301.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-6167123741/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3037105247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-198598417/250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3935984137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-994940509/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-483446007/5000000000) := imul_px (-994940509/10000000000) (-483446007/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1281593289/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1253058857/10000000000) := imul_px (-1281593289/10000000000) (-1253058857/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-408590331/1250000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-149127313/625000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1008080789/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (180688013/625000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2625603/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp305 rp306 h1 h2
  have hx32r : (19855200987134204891/409600000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (397197594612271687803/8192000000000000000) := imul_nn (19855200987134204891/409600000000000000) (397197594612271687803/8192000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (36801/8192) (36895/8192) hx32r (by norm_num)
  have hd32 := dtrig _ (2303/512) (47/8192) (by norm_num) hx32
  have hc32r : (-2183106501/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129434449/625000000) := cos_encl2 _ (2303/512) (isub (-2183106501/10000000000) (-129434449/625000000) (imul_py (-2127046347/10000000000) (-1063505669/5000000000) pt304.1 hd32.1 (by norm_num)) (imul_nx (-28030077/5000000000) (28030077/5000000000) pt304.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4891684471/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9758801097/10000000000) := sin_encl2 _ (2303/512) (iadd (-4891684471/5000000000) (-9758801097/10000000000) (imul_py (-9771165429/10000000000) (-977100461/1000000000) pt304.2 hd32.1 (by norm_num)) (imul_nx (-12203513/10000000000) (12203513/10000000000) pt304.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-2183106501/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-129434449/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4891684471/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-9758801097/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-346309467/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-81024999/2500000000) := imul_px (-346309467/10000000000) (-81024999/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-775975263/5000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1527234163/10000000000) := imul_px (-775975263/5000000000) (-1527234163/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-723006423/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-677534251/2500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (116052763/2500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (272754809/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (40355/262144) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp308 rp309 h1 h2
  have hx33r : (5007872954909008207/102400000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (400724242097092363481/8192000000000000000) := imul_nn (5007872954909008207/102400000000000000) (400724242097092363481/8192000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (645229/131072) (646803/131072) hx33r (by norm_num)
  have hd33 := dtrig _ (5047/1024) (787/131072) (by norm_num) hx33
  have hc33r : (2087704997/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205031561/10000000000) := cos_encl2 _ (5047/1024) (isub (2087704997/10000000000) (2205031561/10000000000) (imul_nn (2146348933/10000000000) (17171101/80000000) pt307.1 hd33.1 (by norm_num)) (imul_nx (-1832623/312500000) (1832623/312500000) pt307.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-9779822673/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9753871357/10000000000) := sin_encl2 _ (5047/1024) (iadd (-9779822673/10000000000) (-9753871357/10000000000) (imul_py (-1953387009/2000000000) (-1953351797/2000000000) pt307.2 hd33.1 (by norm_num)) (imul_px (-3221907/2500000000) (3221907/2500000000) pt307.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (2087704997/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (2205031561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-9779822673/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9753871357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (80346427/2500000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (86028967/2500000000) := imul_nn (80346427/2500000000) (86028967/2500000000) hp33 hc33 (by norm_num)
  have hi33 : (-763116553/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1501531519/10000000000) := imul_px (-763116553/5000000000) (-1501531519/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-3293646407/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-147876321/625000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-531011027/5000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (-68878737/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (1099830137/10000000000) (771948377/5000000000) hM hS33 (by norm_num)
  have e2 := imul_px (-7428903903/5000000000) (-1926788497/10000000000) hT hI33 (by norm_num)
  have e3 := icmul (2651432091/2500000000) (2838955911/2500000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (-630449861/2000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (10972931901/10000000000) := iadd (-630449861/2000000000) (10972931901/10000000000) (iadd (-13757977669/10000000000) (-382891743/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-23039241563/5000000000) (-16546551621/5000000000) hT hS33 (by norm_num)
  have f2 := imul_nx (640357/100000000) (248911419/5000000000) hM hI33 (by norm_num)
  have f3 := icmul (-25182846249/5000000000) (-49550540127/10000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (2974234163/10000000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (4302138389/2500000000) := isub (2974234163/10000000000) (4302138389/2500000000) (isub (-11644076491/2500000000) (-16578569471/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-80652157/5000000000) (-149394137/10000000000) hM hr33 (by norm_num)
  have u2 := imul_px (-21352172557/10000000000) (-5250411421/2500000000) hT hi33 (by norm_num)
  have hY := iadd (-21513476871/10000000000) (-21151039821/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4495162893/10000000000) (120355491/250000000) hT hr33 (by norm_num)
  have v2 := imul_nx (348988771/5000000000) (715421769/10000000000) hM hi33 (by norm_num)
  have hYI := isub (944935281/2500000000) (2058121049/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-19597409679/100000000) (-979389907121/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8741760253/10000000000) (1967359543/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-67437796423/10000000000) (-62952383741/10000000000) hw hr33 (by norm_num)
  have g2 := imul_px (-1501324633/10000000000) (-262520571/2000000000) hwi hi33 (by norm_num)
  have hZ := iadd (-2154347533/312500000) (-16066246649/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1755923/62500000) (338499819/10000000000) hwi hr33 (by norm_num)
  have g4 := imul_nx (147058481493/5000000000) (7477553861/250000000) hw hi33 (by norm_num)
  have hZI := isub (-7470530169/250000000) (-293778463167/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1449836383/2000000000) ≤ PRe2 33 σ t ∧ PRe2 33 σ t ≤ (10783692509/5000000000) := PRe2_encl 33 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (161514107/10000000000) ≤ PIm2 33 σ t ∧ PIm2 33 σ t ≤ (14576818189/10000000000) := PIm2_encl 33 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1449836383/2000000000)^2 ≤ PRe2 33 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (161514107/10000000000)^2 ≤ PIm2 33 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 33 σ t (17/32) (137/256) (114607/8192) (1309121/8388608) (1449836383/2000000000) (161514107/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (137/256)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-119/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11577685/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp215 rp216 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt310.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt310.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt310.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt310.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-104137991/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1328414913/2000000000) := imul_px (-104137991/156250000) (-1328414913/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1877084949/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-371030341/2000000000) := imul_px (-1877084949/10000000000) (-371030341/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (52112009/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (671585087/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1877084949/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-371030341/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (582459/1048576) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp218 rp219 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt311.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt311.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt311.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt311.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5269320813/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5240001191/10000000000) := imul_px (-5269320813/10000000000) (-5240001191/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1824021471/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (925617487/5000000000) := imul_nn (1824021471/10000000000) (925617487/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1934152237/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-470518939/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-26531739/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3916731/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7989573/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp221 rp222 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt312.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt312.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt312.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt312.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (31720119/78125000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4094737199/10000000000) := imul_nn (31720119/78125000) (4094737199/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (24681981/100000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2502118871/10000000000) := imul_nn (24681981/100000000) (2502118871/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (425204599/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2212661443/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1207567311/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (124910107/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3545125/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp224 rp225 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt313.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt313.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt313.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt313.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3679901267/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-182250387/500000000) := imul_px (-3679901267/10000000000) (-182250387/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-2152187753/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2118425883/10000000000) := imul_px (-2152187753/10000000000) (-2118425883/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-6069837/39062500) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1432346297/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (262946869/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (379776257/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6431129/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp227 rp228 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt314.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt314.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt314.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt314.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1912449609/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3853269431/10000000000) := imul_nn (1912449609/5000000000) (3853269431/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-254688261/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-114765723/5000000000) := imul_px (-254688261/10000000000) (-114765723/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1135510473/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1210461567/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (516163/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (150244811/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (185059/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp230 rp231 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt315.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt315.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt315.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt315.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1786907491/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-876195213/5000000000) := imul_px (-1786907491/10000000000) (-876195213/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3051901679/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (308739251/1000000000) := imul_nn (3051901679/10000000000) (308739251/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (96822691/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (167133177/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3060160287/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3237637321/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5513475/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp233 rp234 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt316.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt316.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt316.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt316.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2266847363/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-446307359/2000000000) := imul_px (-2266847363/10000000000) (-446307359/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2432145751/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2396656999/10000000000) := imul_px (-2432145751/10000000000) (-2396656999/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-445683477/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1563004087/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (78501817/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (420490161/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2588337/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp236 rp237 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt317.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt317.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt317.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt317.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2405984671/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2441007111/10000000000) := imul_nn (2405984671/10000000000) (2441007111/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1948449047/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1914034937/10000000000) := imul_px (-1948449047/10000000000) (-1914034937/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (623250763/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (54875189/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1320434511/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-214610923/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4892867/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp239 rp240 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt318.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt318.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt318.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt318.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2021175823/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1027809927/5000000000) := imul_nn (2021175823/10000000000) (1027809927/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (2086882447/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1060707759/5000000000) := imul_nn (2086882447/10000000000) (1060707759/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1322213293/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1466811439/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (11975749/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1048360903/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (581195/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp242 rp243 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt319.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt319.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt319.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt319.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-376228461/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-9199579/62500000) := imul_px (-376228461/2500000000) (-9199579/62500000) hp11 hc11 (by norm_num)
  have hi11 : (2336173961/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (47405427/200000000) := imul_nn (2336173961/10000000000) (47405427/200000000) hp11 hs11 (by norm_num)
  have hS11 : (569756371/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (730845119/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3102621897/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3418632253/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2219009/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp245 rp246 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt320.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt320.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt320.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt320.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2614556631/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1292236743/5000000000) := imul_px (-2614556631/10000000000) (-1292236743/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-569352211/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-541376641/10000000000) := imul_px (-569352211/10000000000) (-541376641/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1475043889/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-70173953/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1266634843/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (719313903/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (531491/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp248 rp249 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt321.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt321.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt321.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt321.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1239439/20000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-592383657/10000000000) := imul_px (-1239439/20000000) (-592383657/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-77780653/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1229480317/5000000000) := imul_px (-77780653/312500000) (-1229480317/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2094763389/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-343033381/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (4428879/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (209147489/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4086599/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp251 rp252 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (86718559/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (220980253/1250000000) := imul_nn (86718559/500000000) (220980253/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1728031833/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1694613551/10000000000) := imul_px (-1728031833/10000000000) (-1694613551/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-360392209/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (52675119/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1683743043/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1276318573/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3938465/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp254 rp255 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt322.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt322.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt322.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt322.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2302559943/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (582805907/2500000000) := imul_nn (2302559943/10000000000) (582805907/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (435990649/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (115511351/2500000000) := imul_nn (435990649/10000000000) (115511351/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (971083867/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2383898747/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-623876197/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-814273169/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (475595/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp257 rp258 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt323.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt323.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt323.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt323.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (257742371/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1061048963/10000000000) := imul_nn (257742371/2500000000) (1061048963/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1005149771/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (15952663/78125000) := imul_nn (1005149771/5000000000) (15952663/78125000) hp16 hs16 (by norm_num)
  have hS16 : (1486568609/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (344494771/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (190636787/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (245533539/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3683301/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp260 rp261 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt324.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt324.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt324.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt324.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-407997367/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-787265003/10000000000) := imul_px (-407997367/5000000000) (-787265003/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1020858431/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (414448527/2000000000) := imul_nn (1020858431/5000000000) (414448527/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (539285621/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2657682707/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (280426401/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (329991033/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3572339/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp263 rp264 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt325.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt325.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt325.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt325.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1988036879/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-489410391/2500000000) := imul_px (-1988036879/10000000000) (-489410391/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (409234301/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (847060553/10000000000) := imul_nn (409234301/5000000000) (847060553/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (33821121/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (700041143/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (905683153/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4146970883/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (433807/2097152) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp266 rp267 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt326.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt326.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt326.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt326.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-491080667/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-483615237/2500000000) := imul_px (-491080667/2500000000) (-483615237/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-741133399/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-712884491/10000000000) := imul_px (-741133399/10000000000) (-712884491/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1795217063/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-246883961/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2881599213/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (429260799/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (422061/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp269 rp270 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt327.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt327.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt327.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt327.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-489165783/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-948908663/10000000000) := imul_px (-489165783/5000000000) (-948908663/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-897856827/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1765040207/10000000000) := imul_px (-897856827/5000000000) (-1765040207/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2773548629/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-545832117/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1085885559/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (333809237/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (822367/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp272 rp273 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt328.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt328.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt328.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt328.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (88391773/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (378140631/10000000000) := imul_nn (88391773/2500000000) (378140631/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1951634731/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1924739977/10000000000) := imul_px (-1951634731/10000000000) (-1924739977/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2419981537/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1805187837/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-216437293/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-7990431/312500000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1604293/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp275 rp276 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt329.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt329.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt329.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt329.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1413982191/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (9030901/62500000) := imul_nn (1413982191/10000000000) (9030901/62500000) hp22 hc22 (by norm_num)
  have hi22 : (-651683287/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1272612241/10000000000) := imul_px (-651683287/5000000000) (-1272612241/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-502999673/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-360243677/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1084557873/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1528306033/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3133159/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp278 rp279 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt330.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt330.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt330.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt330.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (370966323/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (939966313/5000000000) := imul_nn (370966323/2000000000) (939966313/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-219905667/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-197656637/10000000000) := imul_px (-219905667/10000000000) (-197656637/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (848832269/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1519688949/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2389021413/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-172596267/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (765651/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp281 rp282 h1 h2
  have hx24r : (364227215334578743607/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (364227215334578743607/8192000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (502297/1048576) (513511/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (31/64) (5607/1048576) (by norm_num) hx24
  have hc24r : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8874561331/10000000000) := cos_encl2 _ (31/64) (isub (110307941/125000000) (8874561331/10000000000) (imul_nn (1769907009/2000000000) (4424830783/5000000000) pt331.1 hd24.1 (by norm_num)) (imul_px (-4979953/2000000000) (4979953/2000000000) pt331.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1175968709/2500000000) := sin_encl2 _ (31/64) (iadd (2304582761/5000000000) (1175968709/2500000000) (imul_nn (1164121723/2500000000) (2328276733/5000000000) pt331.2 hd24.1 (by norm_num)) (imul_px (-4732137/1000000000) (4732137/1000000000) pt331.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8874561331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1175968709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (100681049/625000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1640249819/10000000000) := imul_nn (100681049/625000000) (1640249819/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (105172759/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (54337403/625000000) := imul_nn (105172759/1250000000) (54337403/625000000) hp24 hs24 (by norm_num)
  have hS24 : (2459729053/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (197496173/625000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1547639341/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-428282111/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (374553/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (3034343/16777216) := rpow_mid 25 (by norm_num) rp284 rp285 h1 h2
  have hx25r : (46113212707570201049/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (46113212707570201049/1024000000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1101143/1048576) (1112745/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1081/1024) (5801/1048576) (by norm_num) hx25
  have hc25r : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974642827/10000000000) := cos_encl2 _ (1081/1024) (isub (4878280849/10000000000) (4974642827/10000000000) (imul_nn (2463212071/5000000000) (2463249767/5000000000) pt332.1 hd25.1 (by norm_num)) (imul_px (-48143293/10000000000) (48143293/10000000000) pt332.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10911913/12500000) := sin_encl2 _ (1081/1024) (iadd (2168721957/2500000000) (10911913/12500000) (imul_nn (135970977/156250000) (87022757/100000000) pt332.2 hd25.1 (by norm_num)) (imul_px (-272547/100000000) (272547/100000000) pt332.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4974642827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (10911913/12500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (217816201/2500000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (449859281/5000000000) := imul_nn (217816201/2500000000) (449859281/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (774670901/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (315766209/2000000000) := imul_nn (774670901/5000000000) (315766209/2000000000) hp25 hs25 (by norm_num)
  have hS25 : (3330993857/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (405965733/1000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (1702461/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (722266823/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1467093/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2971773/16777216) := rpow_mid 26 (by norm_num) rp287 rp288 h1 h2
  have hx26r : (373400669932919683959/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186744319269828811777/4096000000000000000) := imul_nn (373400669932919683959/8192000000000000000) (186744319269828811777/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1676065/1048576) (1687775/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3285/2048) (5855/1048576) (by norm_num) hx26
  have hc26r : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-138101371/5000000000) := cos_encl2 _ (3285/2048) (isub (-387821613/10000000000) (-138101371/5000000000) (imul_py (-166007383/5000000000) (-332009589/10000000000) pt333.1 hd26.1 (by norm_num)) (imul_px (-55806847/10000000000) (55806847/10000000000) pt333.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998170341/5000000000) := sin_encl2 _ (3285/2048) (iadd (999247709/1000000000) (4998170341/5000000000) (imul_nn (4997165491/5000000000) (999448679/1000000000) pt333.2 hd26.1 (by norm_num)) (imul_nx (-463473/2500000000) (463473/2500000000) pt333.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-138101371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998170341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-34347707/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-9661081/2000000000) := imul_px (-34347707/5000000000) (-9661081/2000000000) hp26 hc26 (by norm_num)
  have hi26 : (436898863/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (5533333/31250000) := imul_nn (436898863/2500000000) (5533333/31250000) hp26 hs26 (by norm_num)
  have hS26 : (3262298443/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (160454077/400000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1749297913/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2492933383/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2875519/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (182049/1048576) := rpow_mid 27 (by norm_num) rp290 rp291 h1 h2
  have hx27r : (47215746962756228761/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188907481648821710593/4096000000000000000) := imul_nn (47215746962756228761/1024000000000000000) (188907481648821710593/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1115069/524288) (1120835/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4367/2048) (2883/524288) (by norm_num) hx27
  have hc27r : (-1342836457/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10556351/20000000) := cos_encl2 _ (4367/2048) (isub (-1342836457/2500000000) (-10556351/20000000) (imul_py (-5324800917/10000000000) (-5324720411/10000000000) pt334.1 hd27.1 (by norm_num)) (imul_px (-46544911/10000000000) (46544911/10000000000) pt334.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (337400673/400000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8493705747/10000000000) := sin_encl2 _ (4367/2048) (iadd (337400673/400000000) (8493705747/10000000000) (imul_nn (8464297299/10000000000) (8464425273/10000000000) pt334.2 hd27.1 (by norm_num)) (imul_nx (-14640237/5000000000) (14640237/5000000000) pt334.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1342836457/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-10556351/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (337400673/400000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8493705747/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-466274327/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-452324567/5000000000) := imul_px (-466274327/5000000000) (-452324567/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (1445713707/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (737319297/5000000000) := imul_nn (1445713707/10000000000) (737319297/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (2329749789/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3106702791/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (159750581/500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3967571977/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1377/8192) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (357131/2097152) := rpow_mid 28 (by norm_num) rp293 rp294 h1 h2
  have hx28r : (190946981148770593303/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23873995738720469121/512000000000000000) := imul_nn (190946981148770593303/4096000000000000000) (23873995738720469121/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (345455/131072) (346897/131072) hx28r (by norm_num)
  have hd28 := dtrig _ (5409/2048) (721/131072) (by norm_num) hx28
  have hc28r : (-351996869/400000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2186749573/2500000000) := cos_encl2 _ (5409/2048) (isub (-351996869/400000000) (-2186749573/2500000000) (imul_py (-4386763189/5000000000) (-8773393639/10000000000) pt335.1 hd28.1 (by norm_num)) (imul_px (-26395347/10000000000) (26395347/10000000000) pt335.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (593765971/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4846723081/10000000000) := sin_encl2 _ (5409/2048) (iadd (593765971/1250000000) (4846723081/10000000000) (imul_nn (38387113/80000000) (1199615431/2500000000) pt335.2 hd28.1 (by norm_num)) (imul_nx (-48261357/10000000000) (48261357/10000000000) pt335.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-351996869/400000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2186749573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (593765971/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (4846723081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-299713597/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-735145059/5000000000) := imul_px (-299713597/2000000000) (-735145059/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (798452873/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (825364619/10000000000) := imul_nn (798452873/10000000000) (825364619/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (207795451/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1636412673/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3993464493/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1198234149/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1383815/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (350535/2097152) := rpow_mid 29 (by norm_num) rp296 rp297 h1 h2
  have hx29r : (48239459148393925937/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1544026360699090983/32768000000000000) := imul_nn (48239459148393925937/1024000000000000000) (1544026360699090983/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3278419/1048576) (3290541/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6415/2048) (6061/1048576) (by norm_num) hx29
  have hc29r : (-10000106213/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999433853/5000000000) := cos_encl2 _ (6415/2048) (isub (-10000106213/10000000000) (-4999433853/5000000000) (imul_py (-2499892621/2500000000) (-1999880687/2000000000) pt336.1 hd29.1 (by norm_num)) (imul_px (-535729/10000000000) (535729/10000000000) pt336.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (17440877/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7524137/500000000) := sin_encl2 _ (6415/2048) (iadd (17440877/5000000000) (7524137/500000000) (imul_nn (362037/39062500) (46341511/5000000000) pt336.2 hd29.1 (by norm_num)) (imul_nx (-28899859/5000000000) (28899859/5000000000) pt336.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-10000106213/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-4999433853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (17440877/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (7524137/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-835749443/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-824724621/5000000000) := imul_px (-835749443/5000000000) (-824724621/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (5754219/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (25152907/10000000000) := imul_nn (5754219/10000000000) (25152907/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-420158541/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (-13036569/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (499902339/1250000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4818089503/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2717871/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1377113/8388608) := rpow_mid 30 (by norm_num) rp299 rp300 h1 h2
  have hx30r : (389801028320046179863/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (194946430324781438069/4096000000000000000) := imul_nn (389801028320046179863/8192000000000000000) (194946430324781438069/4096000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3775745/1048576) (3787519/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (3693/1024) (5887/1048576) (by norm_num) hx30
  have hc30r : (-560252787/625000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8913567071/10000000000) := cos_encl2 _ (3693/1024) (isub (-560252787/625000000) (-8913567071/10000000000) (imul_py (-8938876271/10000000000) (-279335481/312500000) pt337.1 hd30.1 (by norm_num)) (imul_nx (-25168321/10000000000) (25168321/10000000000) pt337.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4533096361/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2216327493/5000000000) := sin_encl2 _ (3693/1024) (iadd (-4533096361/10000000000) (-2216327493/5000000000) (imul_py (-4482911/10000000) (-4482840347/10000000000) pt337.2 hd30.1 (by norm_num)) (imul_nx (-50185361/10000000000) (50185361/10000000000) pt337.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-560252787/625000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-8913567071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4533096361/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2216327493/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-735789677/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-18049721/125000000) := imul_px (-735789677/5000000000) (-18049721/125000000) hp30 hc30 (by norm_num)
  have hi30 : (-372087117/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-718080069/10000000000) := imul_px (-372087117/5000000000) (-718080069/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-577974109/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1457014249/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1627522239/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (2050004717/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2670595/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (338333/2097152) := rpow_mid 31 (by norm_num) rp302 rp303 h1 h2
  have hx31r : (393558971544320594793/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (6150807643735212913/128000000000000000) := imul_nn (393558971544320594793/8192000000000000000) (6150807643735212913/128000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (2128381/524288) (2134531/524288) hx31r (by norm_num)
  have hd31 := dtrig _ (4163/1024) (3075/524288) (by norm_num) hx31
  have hc31r : (-3037214171/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1196145413/2000000000) := cos_encl2 _ (4163/1024) (isub (-3037214171/5000000000) (-1196145413/2000000000) (imul_py (-6027629541/10000000000) (-3013762933/5000000000) pt338.1 hd31.1 (by norm_num)) (imul_nx (-46798801/10000000000) (46798801/10000000000) pt338.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-4007277867/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7943713227/10000000000) := sin_encl2 _ (4163/1024) (iadd (-4007277867/5000000000) (-7943713227/10000000000) (imul_py (-7979203101/10000000000) (-398953293/500000000) pt338.2 hd31.1 (by norm_num)) (imul_nx (-35352633/10000000000) (35352633/10000000000) pt338.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-3037214171/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1196145413/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-4007277867/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7943713227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-15312281/156250000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-476005667/5000000000) := imul_px (-15312281/156250000) (-476005667/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1292986243/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1264479209/10000000000) := imul_px (-1292986243/10000000000) (-1264479209/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-164594121/500000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2409025583/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (392411647/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (113421209/400000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2625603/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2661395/16777216) := rpow_mid 32 (by norm_num) rp305 rp306 h1 h2
  have hx32r : (397197594612059664853/8192000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (198645584740823652393/4096000000000000000) := imul_nn (397197594612059664853/8192000000000000000) (198645584740823652393/4096000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4722141/1048576) (4734499/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (9235/2048) (6179/1048576) (by norm_num) hx32
  have hc32r : (-2074895953/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1959428527/10000000000) := cos_encl2 _ (9235/2048) (isub (-2074895953/10000000000) (-1959428527/10000000000) (imul_py (-252147469/1250000000) (-252143091/1250000000) pt339.1 hd32.1 (by norm_num)) (imul_nx (-57716201/10000000000) (57716201/10000000000) pt339.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-9806323219/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2445594919/2500000000) := sin_encl2 _ (9235/2048) (iadd (-9806323219/10000000000) (-2445594919/2500000000) (imul_py (-391777459/400000000) (-489713321/500000000) pt339.2 hd32.1 (by norm_num)) (imul_nx (-1485843/1250000000) (1485843/1250000000) pt339.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-2074895953/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1959428527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-9806323219/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2445594919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-65828773/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-76661727/2500000000) := imul_px (-65828773/2000000000) (-76661727/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-1555591797/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-765462083/5000000000) := imul_px (-1555591797/10000000000) (-765462083/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-724205257/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-2715672491/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (203233219/5000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1304606059/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (40355/262144) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (1309121/8388608) := rpow_mid 33 (by norm_num) rp308 rp309 h1 h2
  have hx33r : (100181060524220056481/2048000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (200409323900625991411/4096000000000000000) := imul_nn (100181060524220056481/2048000000000000000) (200409323900625991411/4096000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (161681/32768) (162063/32768) hx33r (by norm_num)
  have hd33 := dtrig _ (10117/2048) (191/32768) (by norm_num) hx33
  have hc33r : (1099556459/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (462544641/2000000000) := cos_encl2 _ (10117/2048) (isub (1099556459/5000000000) (462544641/2000000000) (imul_nn (2255898899/10000000000) (281992153/1250000000) pt340.1 hd33.1 (by norm_num)) (imul_nx (-56785981/10000000000) (56785981/10000000000) pt340.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-9755364237/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9728899663/10000000000) := sin_encl2 _ (10117/2048) (iadd (-9755364237/10000000000) (-9728899663/10000000000) (imul_py (-97422147/100000000) (-24355123/25000000) pt340.2 hd33.1 (by norm_num)) (imul_px (-13149537/10000000000) (13149537/10000000000) pt340.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (1099556459/5000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (462544641/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-9755364237/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9728899663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (169268039/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (4511527/125000000) := imul_nn (169268039/5000000000) (4511527/125000000) hp33 hc33 (by norm_num)
  have hi33 : (-1522416137/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-374421831/2500000000) := imul_px (-1522416137/10000000000) (-374421831/2500000000) hp33 hs33 (by norm_num)
  have hS33 : (-3282490207/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-2354750331/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-1115949699/10000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (-38616253/2000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (1270893/8388608) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1288523/8388608) := rpow_mid 34 (by norm_num) rp342 rp343 h1 h2
  have hx34r : (404145600644575716291/8192000000000000000) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (40424081237895262921/819200000000000000) := imul_nn (404145600644575716291/8192000000000000000) (40424081237895262921/819200000000000000) hT hL34 (by norm_num)
  have hx34 := ared 7 (2805925/524288) (2812251/524288) hx34r (by norm_num)
  have hd34 := dtrig _ (10973/2048) (3163/524288) (by norm_num) hx34
  have hc34r : (5967848469/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3032169307/5000000000) := cos_encl2 _ (10973/2048) (isub (5967848469/10000000000) (3032169307/5000000000) (imul_nn (6016038799/10000000000) (1504037071/2500000000) pt341.1 hd34.1 (by norm_num)) (imul_nx (-4819033/1000000000) (4819033/1000000000) pt341.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34r : (-8024158369/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7951422833/10000000000) := sin_encl2 _ (10973/2048) (iadd (-8024158369/10000000000) (-7951422833/10000000000) (imul_py (-1996965821/2500000000) (-3993858959/5000000000) pt341.2 hd34.1 (by norm_num)) (imul_px (-7259017/2000000000) (7259017/2000000000) pt341.1 hd34.2 (by norm_num)) (by norm_num))
  have hc34 : (5967848469/10000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (3032169307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc34r; exact hc34r
  have hs34 : (-8024158369/10000000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7951422833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs34r; exact hs34r
  have hr34 : (11301781/125000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (232876533/2500000000) := imul_nn (11301781/125000000) (232876533/2500000000) hp34 hc34 (by norm_num)
  have hi34 : (-38516941/312500000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-602329231/5000000000) := imul_px (-38516941/312500000) (-602329231/5000000000) hp34 hs34 (by norm_num)
  have hS34 : (-2378347727/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-1423244199/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (-2348491811/10000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (-1397739727/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (625665/4194304) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (39651/262144) := rpow_mid 35 (by norm_num) rp345 rp346 h1 h2
  have hx35r : (81493555056601701651/1638400000000000000) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (101890942420220278403/2048000000000000000) := imul_nn (81493555056601701651/1638400000000000000) (101890942420220278403/2048000000000000000) hT hL35 (by norm_num)
  have hx35 := ared 7 (6036881/1048576) (6049391/1048576) hx35r (by norm_num)
  have hd35 := dtrig _ (11803/2048) (6255/1048576) (by norm_num) hx35
  have hc35r : (4324194367/5000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (870782343/1000000000) := cos_encl2 _ (11803/2048) (isub (4324194367/5000000000) (870782343/1000000000) (imul_nn (108475361/125000000) (2169545821/2500000000) pt344.1 hd35.1 (by norm_num)) (imul_nx (-14820073/5000000000) (14820073/5000000000) pt344.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35r : (-313786477/625000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4916960457/10000000000) := sin_encl2 _ (11803/2048) (iadd (-313786477/625000000) (-4916960457/10000000000) (imul_py (-621102031/1250000000) (-4968727841/10000000000) pt344.2 hd35.1 (by norm_num)) (imul_px (-6470923/1250000000) (6470923/1250000000) pt344.1 hd35.2 (by norm_num)) (by norm_num))
  have hc35 : (4324194367/5000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (870782343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc35r; exact hc35r
  have hs35 : (-313786477/625000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4916960457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs35r; exact hs35r
  have hr35 : (1290081533/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (1317115429/10000000000) := imul_nn (1290081533/10000000000) (1317115429/10000000000) hp35 hc35 (by norm_num)
  have hi35 : (-94924527/1250000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-733463779/10000000000) := imul_px (-94924527/1250000000) (-733463779/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-544133097/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (-10612877/1000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (-3107888027/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (-1065601753/5000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have e1 := imul_nx (9866659/2000000000) (510124779/10000000000) hM hS35 (by norm_num)
  have e2 := imul_px (-10872486453/2500000000) (-29815776393/10000000000) hT hI35 (by norm_num)
  have e3 := icmul (9030570731/2000000000) (9219808003/2000000000) (((35:ℕ)):ℝ) (by positivity) hr35 (by norm_num)
  have hPR : (856120569/5000000000) ≤ PRe 35 σ t ∧ PRe 35 σ t ≤ (16793388401/10000000000) := iadd (856120569/5000000000) (16793388401/10000000000) (iadd (-43440612517/10000000000) (-14652825807/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-15228553087/10000000000) (-1484753411/10000000000) hT hS35 (by norm_num)
  have f2 := imul_nx (990676629/10000000000) (1456822513/10000000000) hM hI35 (by norm_num)
  have f3 := icmul (-664471689/250000000) (-5134246453/2000000000) (((35:ℕ)):ℝ) (by positivity) hi35 (by norm_num)
  have hPI : (1797171333/2000000000) ≤ PIm 35 σ t ∧ PIm 35 σ t ≤ (301292969/125000000) := isub (1797171333/2000000000) (301292969/125000000) (isub (-41713439/25000000) (-61885751/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (137/256) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-308698929/5000000000) (-599686337/10000000000) hM hr35 (by norm_num)
  have u2 := imul_px (-10626541239/10000000000) (-10261240639/10000000000) hT hi35 (by norm_num)
  have hY := iadd (-11243939097/10000000000) (-10606374/9765625) u1 u2 (by norm_num)
  have v1 := imul_nn (2256048191/1250000000) (18430933849/10000000000) hT hr35 (by norm_num)
  have v2 := imul_nx (340946053/10000000000) (355966977/10000000000) hM hi35 (by norm_num)
  have hYI := isub (17692418551/10000000000) (4522496949/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1254272461/5000000000) (-2469482421/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-392132655263/2000000000) (-979850952699/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (874382019/1000000000) (9839115143/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-258241985231/10000000000) (-252817523833/10000000000) hw hr35 (by norm_num)
  have g2 := imul_px (-747178681/10000000000) (-641327539/10000000000) hwi hi35 (by norm_num)
  have hZ := iadd (-32373645489/1250000000) (-63364712843/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (225604819/2000000000) (1295925037/10000000000) hwi hr35 (by norm_num)
  have g4 := imul_nx (35934259131/2500000000) (148892027289/10000000000) hw hi35 (by norm_num)
  have hZI := isub (-73882001597/5000000000) (-142441111487/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6526063759/10000000000) ≤ PRe2 35 σ t ∧ PRe2 35 σ t ≤ (4362376899/2000000000) := PRe2_encl 35 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-410956289/10000000000) ≤ PIm2 35 σ t ∧ PIm2 35 σ t ≤ (7459041371/5000000000) := PIm2_encl 35 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6526063759/10000000000)^2 ≤ PRe2 35 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 35 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 35 σ t (17/32) (137/256) (57317/4096) (39651/262144) (6526063759/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp35.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (137/256) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-119/256) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5788845/8388608) := rpow_mid 2 (by norm_num) rp347 rp348 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt214.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt214.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt214.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt214.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-831321589/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-662759609/1000000000) := imul_px (-831321589/1250000000) (-662759609/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-929789167/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5739503/31250000) := imul_px (-929789167/5000000000) (-5739503/31250000) hp2 hs2 (by norm_num)
  have hS2 : (418678411/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (337240391/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-929789167/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5739503/31250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9319349/16777216) := rpow_mid 3 (by norm_num) rp349 rp350 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt217.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt217.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt217.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt217.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5240866953/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-40710013/78125000) := imul_px (-5240866953/10000000000) (-40710013/78125000) hp3 hc3 (by norm_num)
  have hi3 : (458249071/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (465567657/2500000000) := imul_nn (458249071/2500000000) (465567657/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-378287933/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-919238877/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-531641/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6407417/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3994789/8388608) := rpow_mid 4 (by norm_num) rp351 rp352 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt220.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt220.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt220.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt220.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (253162169/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (408431677/1000000000) := imul_nn (253162169/625000000) (408431677/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (97422893/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1234118857/5000000000) := imul_nn (97422893/400000000) (1234118857/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2159155039/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (280729877/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (96359611/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1246933691/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7090255/16777216) := rpow_mid 5 (by norm_num) rp353 rp354 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt223.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt223.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt223.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt223.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-917005867/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3633667651/10000000000) := imul_px (-917005867/2500000000) (-3633667651/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2118846641/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2085844611/10000000000) := imul_px (-2118846641/10000000000) (-2085844611/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1508868429/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-277565727/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (145071817/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (408022771/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3215567/8388608) := rpow_mid 6 (by norm_num) rp355 rp356 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt226.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt226.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt226.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt226.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3796697827/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3824971283/10000000000) := imul_nn (3796697827/10000000000) (3824971283/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-55028073/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-250367777/10000000000) := imul_px (-55028073/2000000000) (-250367777/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1143914699/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (304642831/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (15003269/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (78827497/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5921893/16777216) := rpow_mid 7 (by norm_num) rp357 rp358 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt229.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt229.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt229.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt229.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-438441559/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1719984607/10000000000) := imul_px (-438441559/2500000000) (-1719984607/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (9500051/31250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (307496071/1000000000) := imul_nn (9500051/31250000) (307496071/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (267031581/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (717158041/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3055019589/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (404076963/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (689185/2097152) := rpow_mid 8 (by norm_num) rp359 rp360 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt232.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt232.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt232.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt232.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2264882647/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-69679597/312500000) := imul_px (-2264882647/10000000000) (-69679597/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-1198599753/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1180963071/5000000000) := imul_px (-1198599753/5000000000) (-1180963071/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-346163897/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1512589063/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (657820083/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (435344781/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5176679/16777216) := rpow_mid 9 (by norm_num) rp361 rp362 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt235.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt235.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt235.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt235.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1185686857/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (601504909/2500000000) := imul_nn (1185686857/5000000000) (601504909/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-97465741/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-478813217/2500000000) := imul_px (-97465741/500000000) (-478813217/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (640554229/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (893430573/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1291494737/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-522281653/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (611609/2097152) := rpow_mid 10 (by norm_num) rp363 rp364 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt238.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt238.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt238.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt238.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (63057403/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2052894033/10000000000) := imul_nn (63057403/312500000) (2052894033/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2052913383/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2088002877/10000000000) := imul_nn (2052913383/10000000000) (2088002877/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (21267129/80000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1473162303/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (380709323/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1043439571/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4649565/16777216) := rpow_mid 11 (by norm_num) rp365 rp366 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt241.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt241.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt241.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt241.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-184049761/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-720089401/5000000000) := imul_px (-184049761/1250000000) (-720089401/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2325978679/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (147467739/625000000) := imul_nn (2325978679/10000000000) (147467739/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1185993037/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (376536451/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (123495893/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (680584679/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4438023/16777216) := rpow_mid 12 (by norm_num) rp367 rp368 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt244.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt244.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt244.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt244.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-40521781/156250000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2563850553/10000000000) := imul_px (-40521781/156250000) (-2563850553/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-271682403/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-258187211/5000000000) := imul_px (-271682403/5000000000) (-258187211/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1407400947/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1057704749/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2544032519/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2886548973/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4251933/16777216) := rpow_mid 13 (by norm_num) rp369 rp370 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt247.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt247.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt247.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt247.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-316997333/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-151661307/2500000000) := imul_px (-316997333/5000000000) (-151661307/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1229590603/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-48586087/200000000) := imul_px (-1229590603/5000000000) (-48586087/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-2041395613/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1664349977/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (84851313/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (457244623/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1021651/4194304) := rpow_mid 14 (by norm_num) rp371 rp372 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt250.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt250.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt250.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt250.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (850897443/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1734594009/10000000000) := imul_nn (850897443/5000000000) (1734594009/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-862665151/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-42313627/250000000) := imul_px (-862665151/5000000000) (-42313627/250000000) hp14 hs14 (by norm_num)
  have hS14 : (-339600727/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1097563/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1640478989/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1235300457/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1969235/8388608) := rpow_mid 15 (by norm_num) rp373 rp374 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt253.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt253.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt253.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt253.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (570597063/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1155339911/5000000000) := imul_nn (570597063/2500000000) (1155339911/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (204993887/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (436026763/10000000000) := imul_nn (204993887/5000000000) (436026763/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (77711501/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1190461927/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-246098243/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-399636847/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3804765/16777216) := rpow_mid 16 (by norm_num) rp375 rp376 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt256.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt256.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt256.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt256.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (103808043/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1068503657/10000000000) := imul_nn (103808043/1000000000) (1068503657/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (15459213/78125000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (502610269/2500000000) := imul_nn (15459213/78125000) (502610269/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (596173591/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3449427511/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (748288049/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (605583691/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1841653/8388608) := rpow_mid 17 (by norm_num) rp377 rp378 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt259.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt259.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt259.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt259.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-24622253/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-759887129/10000000000) := imul_px (-24622253/312500000) (-759887129/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (506652463/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2056603341/10000000000) := imul_nn (506652463/2500000000) (2056603341/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2192955859/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1344770191/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2774897901/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3267770723/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (446543/2097152) := rpow_mid 18 (by norm_num) rp379 rp380 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt262.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt262.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt262.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt262.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-195809593/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-481960087/2500000000) := imul_px (-195809593/1000000000) (-481960087/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (165429379/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (171161343/2000000000) := imul_nn (165429379/2000000000) (171161343/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (234859929/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (380850017/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (900511199/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2061788719/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3470461/16777216) := rpow_mid 19 (by norm_num) rp381 rp382 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt265.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt265.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt265.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt265.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-389670533/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1919012367/10000000000) := imul_px (-389670533/2000000000) (-1919012367/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-714579519/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-686992277/10000000000) := imul_px (-714579519/10000000000) (-686992277/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-6693331/39062500) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1157312333/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2887465277/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3436585161/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3376493/16777216) := rpow_mid 20 (by norm_num) rp383 rp384 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt268.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt268.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt268.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt268.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-245987667/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-59696423/625000000) := imul_px (-245987667/2500000000) (-59696423/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-1765366191/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-86759759/500000000) := imul_px (-1765366191/10000000000) (-86759759/500000000) hp20 hs20 (by norm_num)
  have hS20 : (-674360851/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2112455101/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (561049543/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1701389981/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3289473/16777216) := rpow_mid 21 (by norm_num) rp385 rp386 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt271.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt271.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt271.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt271.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (165490189/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (70926673/2000000000) := imul_nn (165490189/5000000000) (70926673/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-482970801/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1905540799/10000000000) := imul_px (-482970801/2500000000) (-1905540799/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1183231513/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-219727717/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-404892059/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-102075409/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3208591/16777216) := rpow_mid 22 (by norm_num) rp387 rp388 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt274.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt274.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt274.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt274.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1384519823/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1415107827/10000000000) := imul_nn (1384519823/10000000000) (1415107827/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-20335507/156250000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-635525457/5000000000) := imul_px (-20335507/156250000) (-635525457/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-981943203/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-342713909/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1055628283/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-368800433/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (783291/4194304) := rpow_mid 23 (by norm_num) rp389 rp390 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt277.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt277.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt277.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt277.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (914987117/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (370981021/2000000000) := imul_nn (914987117/5000000000) (370981021/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-236087999/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-26774573/1250000000) := imul_px (-236087999/10000000000) (-26774573/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (848031031/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (378047799/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-469468913/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-422349579/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (3062609/16777216) := rpow_mid 24 (by norm_num) rp391 rp392 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364227215334789849701/8192000000000000000) := imul_nn (18207070394057968729/409600000000000000) (364227215334789849701/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (61371/131072) (62789/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (485/1024) (709/131072) (by norm_num) hx24
  have hc24r : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4461922163/5000000000) := cos_encl2 _ (485/1024) (isub (4437184317/5000000000) (4461922163/5000000000) (imul_nn (4449520691/5000000000) (4449585789/5000000000) pt280.1 hd24.1 (by norm_num)) (imul_px (-6168187/2500000000) (6168187/2500000000) pt280.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (921871933/2000000000) := sin_encl2 _ (485/1024) (iadd (4513017409/10000000000) (921871933/2000000000) (imul_nn (4561155171/10000000000) (4561221903/10000000000) pt280.2 hd24.1 (by norm_num)) (imul_px (-24068881/5000000000) (24068881/5000000000) pt280.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4461922163/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (921871933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1599988869/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (814504801/5000000000) := imul_nn (1599988869/10000000000) (814504801/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (81366663/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (420709443/5000000000) := imul_nn (81366663/1000000000) (420709443/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (24480199/100000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1570600399/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-306735587/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-84797943/1000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2958983/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2996429/16777216) := rpow_mid 25 (by norm_num) rp393 rp394 h1 h2
  have hx25r : (2305117450083063703/51200000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368905701660772829093/8192000000000000000) := imul_nn (2305117450083063703/51200000000000000) (368905701660772829093/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1090019/1048576) (1101341/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (535/512) (5661/1048576) (by norm_num) hx25
  have hc25r : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5066387971/10000000000) := cos_encl2 _ (535/512) (isub (310808051/625000000) (5066387971/10000000000) (imul_nn (627452727/1250000000) (5019694971/10000000000) pt283.1 hd25.1 (by norm_num)) (imul_px (-46693/10000000) (46693/10000000) pt283.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8675953323/10000000000) := sin_encl2 _ (535/512) (iadd (107770339/125000000) (8675953323/10000000000) (imul_nn (10810909/12500000) (8648853243/10000000000) pt283.2 hd25.1 (by norm_num)) (imul_px (-338751/125000000) (338751/125000000) pt283.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5066387971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8675953323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (877071131/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (180972479/2000000000) := imul_nn (877071131/10000000000) (180972479/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (1520588879/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1549534687/10000000000) := imul_nn (1520588879/10000000000) (1549534687/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3325091031/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4046063193/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-409033/312500000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (701555257/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (362135/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2934191/16777216) := rpow_mid 26 (by norm_num) rp395 rp396 h1 h2
  have hx26r : (18665635066319656473/409600000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373400669933131019267/8192000000000000000) := imul_nn (18665635066319656473/409600000000000000) (373400669933131019267/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1664797/1048576) (1676515/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3263/2048) (5859/1048576) (by norm_num) hx26
  have hc26r : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168769837/10000000000) := cos_encl2 _ (3263/2048) (isub (-280496703/10000000000) (-168769837/10000000000) (imul_py (-14039689/625000000) (-56157879/2500000000) pt286.1 hd26.1 (by norm_num)) (imul_px (-55861679/10000000000) (55861679/10000000000) pt286.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998731803/10000000000) := sin_encl2 _ (3263/2048) (iadd (2499016351/2500000000) (9998731803/10000000000) (imul_nn (999732057/1000000000) (9997476637/10000000000) pt286.2 hd26.1 (by norm_num)) (imul_nx (-627583/5000000000) (627583/5000000000) pt286.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-168769837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9998731803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-9811293/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-14571539/5000000000) := imul_px (-9811293/2000000000) (-14571539/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1726114819/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (874346163/5000000000) := imul_nn (1726114819/10000000000) (874346163/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (1638017283/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (803384023/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1713025763/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2450247583/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (177421/1048576) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (718881/4194304) := rpow_mid 27 (by norm_num) rp397 rp398 h1 h2
  have hx27r : (2360231175666673367/51200000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377725975702261280003/8192000000000000000) := imul_nn (2360231175666673367/51200000000000000) (377725975702261280003/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (554687/262144) (557633/262144) hx27r (by norm_num)
  have hd27 := dtrig _ (4345/2048) (1473/262144) (by norm_num) hx27
  have hc27r : (-66018121/125000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037121139/2000000000) := cos_encl2 _ (4345/2048) (isub (-66018121/125000000) (-1037121139/2000000000) (imul_py (-5233568999/10000000000) (-654185797/1250000000) pt289.1 hd27.1 (by norm_num)) (imul_px (-47880681/10000000000) (47880681/10000000000) pt289.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1061449201/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1710108699/2000000000) := sin_encl2 _ (4345/2048) (iadd (1061449201/1250000000) (1710108699/2000000000) (imul_nn (852100129/1000000000) (8521135813/10000000000) pt289.2 hd27.1 (by norm_num)) (imul_nx (-14703841/5000000000) (14703841/5000000000) pt289.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-66018121/125000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1037121139/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1061449201/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1710108699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-181042377/2000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-877414081/10000000000) := imul_px (-181042377/2000000000) (-877414081/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (287358671/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (366379217/2500000000) := imul_nn (287358671/2000000000) (366379217/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (2370822681/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1569753017/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1574909559/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3915764451/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1391813/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2820101/16777216) := rpow_mid 28 (by norm_num) rp399 rp400 h1 h2
  have hx28r : (9545099819394162041/204800000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47736745287219093891/1024000000000000000) := imul_nn (9545099819394162041/204800000000000000) (47736745287219093891/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (688031/262144) (691041/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (5387/2048) (1505/262144) (by norm_num) hx28
  have hc28r : (-1749912643/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086655429/1250000000) := cos_encl2 _ (5387/2048) (isub (-1749912643/2000000000) (-1086655429/1250000000) (imul_py (-872147519/1000000000) (-8721331457/10000000000) pt292.1 hd28.1 (by norm_num)) (imul_px (-1123521/400000000) (1123521/400000000) pt292.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (242113913/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (617812619/1250000000) := sin_encl2 _ (5387/2048) (iadd (242113913/500000000) (617812619/1250000000) (imul_nn (4892349291/10000000000) (4892429921/10000000000) pt292.2 hd28.1 (by norm_num)) (imul_nx (-50071031/10000000000) (50071031/10000000000) pt292.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1749912643/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1086655429/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (242113913/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (617812619/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-735361933/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-180294651/1250000000) := imul_px (-735361933/5000000000) (-180294651/1250000000) hp28 hc28 (by norm_num)
  have hi28 : (80341647/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (830790513/10000000000) := imul_nn (80341647/1000000000) (830790513/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (180019763/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (848574413/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (988308897/2500000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1186638741/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2731465/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2767635/16777216) := rpow_mid 29 (by norm_num) rp401 rp402 h1 h2
  have hx29r : (2411404726248386239/51200000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3087325385498904693/65536000000000000) := imul_nn (2411404726248386239/51200000000000000) (3087325385498904693/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1633391/524288) (1639313/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (799/256) (2961/524288) (by norm_num) hx29
  have hc29r : (-9999056677/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9996581973/10000000000) := cos_encl2 _ (799/256) (isub (-9999056677/10000000000) (-9996581973/10000000000) (imul_py (-9997899049/10000000000) (-9997739601/10000000000) pt295.1 hd29.1 (by norm_num)) (imul_px (-289407/2500000000) (289407/2500000000) pt295.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (74253341/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (16339963/625000000) := sin_encl2 _ (799/256) (iadd (74253341/5000000000) (16339963/625000000) (imul_nn (20497141/1000000000) (5124367/250000000) pt295.2 hd29.1 (by norm_num)) (imul_nx (-7058091/1250000000) (7058091/1250000000) pt295.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-9999056677/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-9996581973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (74253341/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (16339963/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1649483397/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-203440441/1250000000) := imul_px (-1649483397/10000000000) (-203440441/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (6044519/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (8625613/2000000000) := imul_nn (6044519/2500000000) (8625613/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-374692291/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (34812649/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (124294177/312500000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4789683029/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (167625/1048576) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (679469/4194304) := rpow_mid 30 (by norm_num) rp403 rp404 h1 h2
  have hx30r : (19485459799537066361/409600000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389801028320257973599/8192000000000000000) := imul_nn (19485459799537066361/409600000000000000) (389801028320257973599/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3763951/1048576) (3775761/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7363/2048) (5905/1048576) (by norm_num) hx30
  have hc30r : (-2253333769/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8963835811/10000000000) := cos_encl2 _ (7363/2048) (isub (-2253333769/2500000000) (-8963835811/10000000000) (imul_py (-8988656709/10000000000) (-4494257089/5000000000) pt298.1 hd30.1 (by norm_num)) (imul_nx (-24678367/10000000000) (24678367/10000000000) pt298.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-886572357/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-433155401/1000000000) := sin_encl2 _ (7363/2048) (iadd (-886572357/2000000000) (-433155401/1000000000) (imul_py (-2191121321/5000000000) (-4382173153/10000000000) pt298.2 hd30.1 (by norm_num)) (imul_nx (-50619143/10000000000) (50619143/10000000000) pt298.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-2253333769/2500000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-8963835811/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-886572357/2000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-433155401/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-730071279/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-35823893/250000000) := imul_px (-730071279/5000000000) (-35823893/250000000) hp30 hc30 (by norm_num)
  have hi30 : (-718114893/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-692440739/10000000000) := imul_px (-718114893/10000000000) (-692440739/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-110476357/500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-681665211/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3259298771/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (409724229/1000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1317505/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (333825/2097152) := rpow_mid 31 (by norm_num) rp405 rp406 h1 h2
  have hx31r : (19673312694489976071/409600000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12298717860766640723/256000000000000000) := imul_nn (19673312694489976071/409600000000000000) (12298717860766640723/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4244471/1048576) (4256777/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (4151/1024) (6153/1048576) (by norm_num) hx31
  have hc31r : (-6167123741/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3037105247/5000000000) := cos_encl2 _ (4151/1024) (isub (-6167123741/10000000000) (-3037105247/5000000000) (imul_py (-6120719807/10000000000) (-1530153607/2500000000) pt301.1 hd31.1 (by norm_num)) (imul_nx (-23201967/5000000000) (23201967/5000000000) pt301.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-198598417/250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3935984137/5000000000) := sin_encl2 _ (4151/1024) (iadd (-198598417/250000000) (-3935984137/5000000000) (imul_py (-988502569/1250000000) (-3953942201/5000000000) pt301.2 hd31.1 (by norm_num)) (imul_nx (-1122379/312500000) (1122379/312500000) pt301.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-6167123741/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3037105247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-198598417/250000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3935984137/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-981683771/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-954008423/10000000000) := imul_px (-981683771/10000000000) (-954008423/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1264517147/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-618181083/5000000000) := imul_px (-1264517147/10000000000) (-618181083/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-3191210911/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-463467769/2000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (249347703/1250000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (715220031/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2590297/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (328201/2097152) := rpow_mid 32 (by norm_num) rp407 rp408 h1 h2
  have hx32r : (19855200987134204891/409600000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (397197594612271687803/8192000000000000000) := imul_nn (19855200987134204891/409600000000000000) (397197594612271687803/8192000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (36801/8192) (36895/8192) hx32r (by norm_num)
  have hd32 := dtrig _ (2303/512) (47/8192) (by norm_num) hx32
  have hc32r : (-2183106501/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129434449/625000000) := cos_encl2 _ (2303/512) (isub (-2183106501/10000000000) (-129434449/625000000) (imul_py (-2127046347/10000000000) (-1063505669/5000000000) pt304.1 hd32.1 (by norm_num)) (imul_nx (-28030077/5000000000) (28030077/5000000000) pt304.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4891684471/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9758801097/10000000000) := sin_encl2 _ (2303/512) (iadd (-4891684471/5000000000) (-9758801097/10000000000) (imul_py (-9771165429/10000000000) (-977100461/1000000000) pt304.2 hd32.1 (by norm_num)) (imul_nx (-12203513/10000000000) (12203513/10000000000) pt304.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-2183106501/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-129434449/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4891684471/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-9758801097/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-68330549/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-319741883/10000000000) := imul_px (-68330549/2000000000) (-319741883/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1531081901/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-753348863/5000000000) := imul_px (-1531081901/10000000000) (-753348863/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-441607957/1250000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-329635091/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (463699723/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (677091199/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (607764699/5000000000) (1642229591/10000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (6485682893/10000000000) (1894516383/1000000000) hT hI32 (by norm_num)
  have e3 := icmul (-68330549/62500000) (-319741883/312500000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-3231675549/10000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (2071130633/2000000000) := iadd (-3231675549/10000000000) (2071130633/2000000000) (iadd (7701212291/10000000000) (20587393421/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9885031861/2000000000) (-3688436399/1000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-25179329/400000000) (-213736591/10000000000) hM hI32 (by norm_num)
  have f3 := icmul (-1531081901/312500000) (-753348863/156250000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (-498547741/5000000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (12739740067/10000000000) := isub (-498547741/5000000000) (12739740067/10000000000) (isub (-24605711357/5000000000) (-7250976153/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (137/256) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (9/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4605657/312500000) (19851893/1250000000) hM hr32 (by norm_num)
  have u2 := imul_px (-21420007743/10000000000) (-21073904473/10000000000) hT hi32 (by norm_num)
  have hY := iadd (-21272626719/10000000000) (-20915089329/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-298735017/625000000) (-2236085507/5000000000) hT hr32 (by norm_num)
  have v2 := imul_nx (694493483/10000000000) (711713853/10000000000) hM hi32 (by norm_num)
  have hYI := isub (-43931793/80000000) (-5166664497/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125289917/500000000) (-2466735839/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979869110659/5000000000) (-97938853383/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1966896057/2000000000) (10929775239/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (62630306799/10000000000) (1673874857/250000000) hw hr32 (by norm_num)
  have g2 := imul_px (-836719053/5000000000) (-370439727/2500000000) hwi hi32 (by norm_num)
  have hZ := iadd (60956868693/10000000000) (16368308843/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-93354693/2500000000) (-78612381/2500000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (147564247679/5000000000) (37506496517/1250000000) hw hi32 (by norm_num)
  have hZI := isub (-75106347727/2500000000) (-147721472441/5000000000) g3 g4 (by norm_num)
  have hPR2 : (92307637/125000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (21162469743/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (803878977/10000000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (7358047231/5000000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (92307637/125000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (803878977/10000000000)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 32 σ t (137/256) (69/128) (114607/8192) (328201/2097152) (92307637/125000000) (803878977/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

end RB2_H_c65
end EM

#print axioms EM.RB2_H_c65.tile0
#print axioms EM.RB2_H_c65.tile1
#print axioms EM.RB2_H_c65.tile2
#print axioms EM.RB2_H_c65.tile3
#print axioms EM.RB2_H_c65.tile4
#print axioms EM.RB2_H_c65.tile5
#print axioms EM.RB2_H_c65.tile6
#print axioms EM.RB2_H_c65.tile7
#print axioms EM.RB2_H_c65.tile8
#print axioms EM.RB2_H_c65.tile9
