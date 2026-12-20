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
namespace RB2_H_c67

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

theorem pt0 : ((-9628459089/10000000000) ≤ Real.cos (3497/1024) ∧ Real.cos (3497/1024) ≤ (-601778693/625000000)) ∧ ((-2700513947/10000000000) ≤ Real.sin (3497/1024) ∧ Real.sin (3497/1024) ≤ (-1350256973/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 140 256 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2878791/4194304) :=
  rpow_hi 2 (by norm_num) (139/256) 139 256 (2878791/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-9439435379/10000000000) ≤ Real.cos (5745/2048) ∧ Real.cos (5745/2048) ≤ (-4719717689/5000000000)) ∧ ((1650534741/5000000000) ≤ Real.sin (5745/2048) ∧ Real.sin (5745/2048) ≤ (3301069483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 140 256 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (9239705/16777216) :=
  rpow_hi 3 (by norm_num) (139/256) 139 256 (9239705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8538997361/10000000000) ≤ Real.cos (1121/2048) ∧ Real.cos (1121/2048) ≤ (4269498681/5000000000)) ∧ ((325273467/625000000) ≤ Real.sin (1121/2048) ∧ Real.sin (1121/2048) ≤ (5204375473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 140 256 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7903515/16777216) :=
  rpow_hi 4 (by norm_num) (139/256) 139 256 (7903515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 140 256 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (7001663/16777216) :=
  rpow_hi 5 (by norm_num) (139/256) 139 256 (7001663/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 140 256 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (6341737/16777216) :=
  rpow_hi 6 (by norm_num) (139/256) 139 256 (6341737/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-499441221/1000000000) ≤ Real.cos (67/32) ∧ Real.cos (67/32) ≤ (-4994412209/10000000000)) ∧ ((8663477747/10000000000) ≤ Real.sin (67/32) ∧ Real.sin (67/32) ≤ (2165869437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 140 256 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (5832547/16777216) :=
  rpow_hi 7 (by norm_num) (139/256) 139 256 (5832547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-3408144911/5000000000) ≤ Real.cos (8115/2048) ∧ Real.cos (8115/2048) ≤ (-6816289821/10000000000)) ∧ ((-3658489889/5000000000) ≤ Real.sin (8115/2048) ∧ Real.sin (8115/2048) ≤ (-7316979777/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 140 256 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2712317/8388608) :=
  rpow_hi 8 (by norm_num) (139/256) 139 256 (2712317/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3910294027/5000000000) ≤ Real.cos (5745/1024) ∧ Real.cos (5745/1024) ≤ (1564117611/2000000000)) ∧ ((-6232046413/10000000000) ≤ Real.sin (5745/1024) ∧ Real.sin (5745/1024) ≤ (-1558011603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 140 256 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (79509/262144) :=
  rpow_hi 9 (by norm_num) (139/256) 139 256 (79509/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((6957954421/10000000000) ≤ Real.cos (1641/2048) ∧ Real.cos (1641/2048) ≤ (3478977211/5000000000)) ∧ ((1436480007/2000000000) ≤ Real.sin (1641/2048) ∧ Real.sin (1641/2048) ≤ (1795600009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 140 256 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2402821/8388608) :=
  rpow_hi 10 (by norm_num) (139/256) 139 256 (2402821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 140 256 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4563273/16777216) :=
  rpow_hi 11 (by norm_num) (139/256) 139 256 (4563273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9779353109/10000000000) ≤ Real.cos (6865/2048) ∧ Real.cos (6865/2048) ≤ (-2444838277/2500000000)) ∧ ((-208907941/1000000000) ≤ Real.sin (6865/2048) ∧ Real.sin (6865/2048) ≤ (-2089079409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 140 256 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4352697/16777216) :=
  rpow_hi 12 (by norm_num) (139/256) 139 256 (4352697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2379172977/10000000000) ≤ Real.cos (9159/2048) ∧ Real.cos (9159/2048) ≤ (-148698311/625000000)) ∧ ((-9712854161/10000000000) ≤ Real.sin (9159/2048) ∧ Real.sin (9159/2048) ≤ (-121410677/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 140 256 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2083789/8388608) :=
  rpow_hi 13 (by norm_num) (139/256) 139 256 (2083789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 140 256 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (4003211/16777216) :=
  rpow_hi 14 (by norm_num) (139/256) 139 256 (4003211/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4908688407/5000000000) ≤ Real.cos (49/256) ∧ Real.cos (49/256) ≤ (1963475363/2000000000)) ∧ ((59449891/312500000) ≤ Real.sin (49/256) ∧ Real.sin (49/256) ≤ (1902396513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 140 256 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3856021/16777216) :=
  rpow_hi 15 (by norm_num) (139/256) 139 256 (3856021/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((9174469/20000000) ≤ Real.cos (2241/2048) ∧ Real.cos (2241/2048) ≤ (4587234501/10000000000)) ∧ ((8885790883/10000000000) ≤ Real.sin (2241/2048) ∧ Real.sin (2241/2048) ≤ (2221447721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 140 256 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3723237/16777216) :=
  rpow_hi 16 (by norm_num) (139/256) 139 256 (3723237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-3630941003/10000000000) ≤ Real.cos (1989/1024) ∧ Real.cos (1989/1024) ≤ (-1815470501/5000000000)) ∧ ((2329381187/2500000000) ≤ Real.sin (1989/1024) ∧ Real.sin (1989/1024) ≤ (9317524749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 140 256 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3602673/16777216) :=
  rpow_hi 17 (by norm_num) (139/256) 139 256 (3602673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-575807797/625000000) ≤ Real.cos (351/128) ∧ Real.cos (351/128) ≤ (-9212924751/10000000000)) ∧ ((972175959/2500000000) ≤ Real.sin (351/128) ∧ Real.sin (351/128) ≤ (3888703837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 140 256 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3492581/16777216) :=
  rpow_hi 18 (by norm_num) (139/256) 139 256 (3492581/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9369695251/10000000000) ≤ Real.cos (7165/2048) ∧ Real.cos (7165/2048) ≤ (-37478781/40000000)) ∧ ((-873527723/2500000000) ≤ Real.sin (7165/2048) ∧ Real.sin (7165/2048) ≤ (-3494110891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 140 256 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (847885/4194304) :=
  rpow_hi 19 (by norm_num) (139/256) 139 256 (847885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4759820803/10000000000) ≤ Real.cos (8635/2048) ∧ Real.cos (8635/2048) ≤ (-2379910401/5000000000)) ∧ ((-4397274893/5000000000) ≤ Real.sin (8635/2048) ∧ Real.sin (8635/2048) ≤ (-1758909957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 140 256 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3298387/16777216) :=
  rpow_hi 20 (by norm_num) (139/256) 139 256 (3298387/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1854568929/10000000000) ≤ Real.cos (10033/2048) ∧ Real.cos (10033/2048) ≤ (185456893/1000000000)) ∧ ((-9826524009/10000000000) ≤ Real.sin (10033/2048) ∧ Real.sin (10033/2048) ≤ (-1228315501/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (35/64) 140 256 (3174175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (3212155/16777216) :=
  rpow_hi 21 (by norm_num) (139/256) 139 256 (3212155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (35/64) 140 256 (3094441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (783009/4194304) :=
  rpow_hi 22 (by norm_num) (139/256) 139 256 (783009/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4969057007/5000000000) ≤ Real.cos (395/64) ∧ Real.cos (395/64) ≤ (1987622803/2000000000)) ∧ ((-1110805941/10000000000) ≤ Real.sin (395/64) ∧ Real.sin (395/64) ≤ (-55540297/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (35/64) 140 256 (3020123/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (1528673/8388608) :=
  rpow_hi 23 (by norm_num) (139/256) 139 256 (1528673/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((1769932313/2000000000) ≤ Real.cos (31/64) ∧ Real.cos (31/64) ≤ (4424830783/5000000000)) ∧ ((931310693/2000000000) ≤ Real.sin (31/64) ∧ Real.sin (31/64) ≤ (2328276733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (35/64) 140 256 (1475321/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2987505/16777216) :=
  rpow_hi 24 (by norm_num) (139/256) 139 256 (2987505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((4926499533/10000000000) ≤ Real.cos (1081/1024) ∧ Real.cos (1081/1024) ≤ (2463249767/5000000000)) ∧ ((8702275699/10000000000) ≤ Real.sin (1081/1024) ∧ Real.sin (1081/1024) ≤ (87022757/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (35/64) 140 256 (721375/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (91313/524288) :=
  rpow_hi 25 (by norm_num) (139/256) 139 256 (91313/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-166007383/5000000000) ≤ Real.cos (3285/2048) ∧ Real.cos (3285/2048) ≤ (-66402953/2000000000)) ∧ ((9994486789/10000000000) ≤ Real.sin (3285/2048) ∧ Real.sin (3285/2048) ≤ (999448679/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (35/64) 140 256 (706067/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2860447/16777216) :=
  rpow_hi 26 (by norm_num) (139/256) 139 256 (2860447/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-5324800917/10000000000) ≤ Real.cos (4367/2048) ∧ Real.cos (4367/2048) ≤ (-1331200229/2500000000)) ∧ ((1058053159/1250000000) ≤ Real.sin (4367/2048) ∧ Real.sin (4367/2048) ≤ (8464425273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 27 (by norm_num) (35/64) 140 256 (2766575/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (700607/4194304) :=
  rpow_hi 27 (by norm_num) (139/256) 139 256 (700607/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-4386763189/5000000000) ≤ Real.cos (5409/2048) ∧ Real.cos (5409/2048) ≤ (-8773526377/10000000000)) ∧ ((4798461723/10000000000) ≤ Real.sin (5409/2048) ∧ Real.sin (5409/2048) ≤ (1199615431/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 28 (by norm_num) (35/64) 140 256 (2712095/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2747633/16777216) :=
  rpow_hi 28 (by norm_num) (139/256) 139 256 (2747633/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-2499892621/2500000000) ≤ Real.cos (6415/2048) ∧ Real.cos (6415/2048) ≤ (-9999570483/10000000000)) ∧ ((92683021/10000000000) ≤ Real.sin (6415/2048) ∧ Real.sin (6415/2048) ≤ (46341511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 29 (by norm_num) (35/64) 140 256 (2660545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2695777/16777216) :=
  rpow_hi 29 (by norm_num) (139/256) 139 256 (2695777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-8938876271/10000000000) ≤ Real.cos (3693/1024) ∧ Real.cos (3693/1024) ≤ (-893887627/1000000000)) ∧ ((-4482911/10000000) ≤ Real.sin (3693/1024) ∧ Real.sin (3693/1024) ≤ (-4482910999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (2611673/16777216) ≤ (((30:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 30 (by norm_num) (35/64) 140 256 (2611673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (165413/1048576) :=
  rpow_hi 30 (by norm_num) (139/256) 139 256 (165413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-6027629541/10000000000) ≤ Real.cos (4163/1024) ∧ Real.cos (4163/1024) ≤ (-301381477/500000000)) ∧ ((-7979203101/10000000000) ≤ Real.sin (4163/1024) ∧ Real.sin (4163/1024) ≤ (-79792031/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (1282629/8388608) ≤ (((31:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 31 (by norm_num) (35/64) 140 256 (1282629/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2599905/16777216) :=
  rpow_hi 31 (by norm_num) (139/256) 139 256 (2599905/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-252147469/1250000000) ≤ Real.cos (9235/2048) ∧ Real.cos (9235/2048) ≤ (-2017179751/10000000000)) ∧ ((-391777459/400000000) ≤ Real.sin (9235/2048) ∧ Real.sin (9235/2048) ≤ (-4897218237/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2521103/16777216) ≤ (((32:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 32 (by norm_num) (35/64) 140 256 (2521103/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2555471/16777216) :=
  rpow_hi 32 (by norm_num) (139/256) 139 256 (2555471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (139/256) 139 256 (11515159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 138 256 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-2362665793/2500000000) ≤ Real.cos (719/256) ∧ Real.cos (719/256) ≤ (-9450663171/10000000000)) ∧ ((3268786567/10000000000) ≤ Real.sin (719/256) ∧ Real.sin (719/256) ≤ (408598321/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (139/256) 139 256 (2309925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 138 256 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((266126381/312500000) ≤ Real.cos (565/1024) ∧ Real.cos (565/1024) ≤ (8516044193/10000000000)) ∧ ((1310462497/2500000000) ≤ Real.sin (565/1024) ∧ Real.sin (565/1024) ≤ (5241849989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (139/256) 139 256 (3951755/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 138 256 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-8611788323/10000000000) ≤ Real.cos (3763/1024) ∧ Real.cos (3763/1024) ≤ (-4305894161/5000000000)) ∧ ((-2541510471/5000000000) ≤ Real.sin (3763/1024) ∧ Real.sin (3763/1024) ≤ (-5083020941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (139/256) 139 256 (3500829/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 138 256 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((199673921/200000000) ≤ Real.cos (12751/2048) ∧ Real.cos (12751/2048) ≤ (9983696051/10000000000)) ∧ ((-71350059/1250000000) ≤ Real.sin (12751/2048) ∧ Real.sin (12751/2048) ≤ (-570800471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (139/256) 139 256 (1585433/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 138 256 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-5053518047/10000000000) ≤ Real.cos (2151/1024) ∧ Real.cos (2151/1024) ≤ (-2526759023/5000000000)) ∧ ((4314567051/5000000000) ≤ Real.sin (2151/1024) ∧ Real.sin (2151/1024) ≤ (8629134103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (139/256) 139 256 (2916271/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 138 256 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (139/256) 139 256 (5424629/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 138 256 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((7866022753/10000000000) ≤ Real.cos (11505/2048) ∧ Real.cos (11505/2048) ≤ (3933011377/5000000000)) ∧ ((-771825009/1250000000) ≤ Real.sin (11505/2048) ∧ Real.sin (11505/2048) ≤ (-6174600071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (139/256) 139 256 (5088571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 138 256 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((6901630153/10000000000) ≤ Real.cos (1657/2048) ∧ Real.cos (1657/2048) ≤ (3450815077/5000000000)) ∧ ((452283707/625000000) ≤ Real.sin (1657/2048) ∧ Real.sin (1657/2048) ≤ (7236539313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (139/256) 139 256 (4805637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 138 256 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-541131289/1000000000) ≤ Real.cos (1097/512) ∧ Real.cos (1097/512) ≤ (-5411312889/10000000000)) ∧ ((4204690619/5000000000) ≤ Real.sin (1097/512) ∧ Real.sin (1097/512) ≤ (8409381239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (139/256) 139 256 (1140817/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 138 256 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-4880837703/5000000000) ≤ Real.cos (3441/1024) ∧ Real.cos (3441/1024) ≤ (-1952335081/2000000000)) ∧ ((-2170182777/10000000000) ≤ Real.sin (3441/1024) ∧ Real.sin (3441/1024) ≤ (-271272847/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (139/256) 139 256 (1088173/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 138 256 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-2298467659/10000000000) ≤ Real.cos (1147/256) ∧ Real.cos (1147/256) ≤ (-1149233829/5000000000)) ∧ ((-9732268309/10000000000) ≤ Real.sin (1147/256) ∧ Real.sin (1147/256) ≤ (-2433067077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (139/256) 139 256 (4167573/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 138 256 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((721300009/1000000000) ≤ Real.cos (11301/2048) ∧ Real.cos (11301/2048) ≤ (7213000091/10000000000)) ∧ ((-1731556917/2500000000) ≤ Real.sin (11301/2048) ∧ Real.sin (11301/2048) ≤ (-6926227667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (139/256) 139 256 (2001603/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 138 256 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((1960055513/2000000000) ≤ Real.cos (205/1024) ∧ Real.cos (205/1024) ≤ (4900138783/5000000000)) ∧ ((994303731/5000000000) ≤ Real.sin (205/1024) ∧ Real.sin (205/1024) ≤ (1988607463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (139/256) 139 256 (241001/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 138 256 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((2252300869/5000000000) ≤ Real.cos (565/512) ∧ Real.cos (565/512) ≤ (4504601739/10000000000)) ∧ ((8927965231/10000000000) ≤ Real.sin (565/512) ∧ Real.sin (565/512) ≤ (557997827/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (139/256) 139 256 (116351/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 138 256 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-929306347/2500000000) ≤ Real.cos (3997/2048) ∧ Real.cos (3997/2048) ≤ (-3717225387/10000000000)) ∧ ((9283438771/10000000000) ≤ Real.sin (3997/2048) ∧ Real.sin (3997/2048) ≤ (2320859693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (139/256) 139 256 (900667/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 138 256 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-9250460469/10000000000) ≤ Real.cos (1409/512) ∧ Real.cos (1409/512) ≤ (-2312615117/2500000000)) ∧ ((3798549871/10000000000) ≤ Real.sin (1409/512) ∧ Real.sin (1409/512) ≤ (237409367/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (139/256) 139 256 (109143/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 138 256 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-4667563419/5000000000) ≤ Real.cos (7185/2048) ∧ Real.cos (7185/2048) ≤ (-9335126837/10000000000)) ∧ ((-3585443757/10000000000) ≤ Real.sin (7185/2048) ∧ Real.sin (7185/2048) ≤ (-896360939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (139/256) 139 256 (3391535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 138 256 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-4669393667/10000000000) ≤ Real.cos (541/128) ∧ Real.cos (541/128) ≤ (-2334696833/5000000000)) ∧ ((-176857867/200000000) ≤ Real.sin (541/128) ∧ Real.sin (541/128) ≤ (-8842893349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (139/256) 139 256 (1649191/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 138 256 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((1955229923/10000000000) ≤ Real.cos (5027/1024) ∧ Real.cos (5027/1024) ≤ (488807481/2500000000)) ∧ ((-9806991177/10000000000) ≤ Real.sin (5027/1024) ∧ Real.sin (5027/1024) ≤ (-1225873897/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (139/256) 139 256 (1606075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 138 256 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((3748701753/5000000000) ≤ Real.cos (11387/2048) ∧ Real.cos (11387/2048) ≤ (7497403507/10000000000)) ∧ ((-6617321261/10000000000) ≤ Real.sin (11387/2048) ∧ Real.sin (11387/2048) ≤ (-330866063/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (139/256) 139 256 (3132031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 138 256 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (139/256) 139 256 (3057341/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 138 256 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (139/256) 139 256 (746875/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 138 256 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((1209252447/2500000000) ≤ Real.cos (2183/2048) ∧ Real.cos (2183/2048) ≤ (4837009789/10000000000)) ∧ ((1094041649/1250000000) ≤ Real.sin (2183/2048) ∧ Real.sin (2183/2048) ≤ (8752333193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (139/256) 139 256 (2922011/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((25:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (739747/4194304) :=
  rpow_hi 25 (by norm_num) (69/128) 138 256 (739747/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (139/256) 139 256 (1430221/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((26:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2897085/16777216) :=
  rpow_hi 26 (by norm_num) (69/128) 138 256 (2897085/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-1353854597/2500000000) ≤ Real.cos (4389/2048) ∧ Real.cos (4389/2048) ≤ (-5415418387/10000000000)) ∧ ((8406737993/10000000000) ≤ Real.sin (4389/2048) ∧ Real.sin (4389/2048) ≤ (4203368997/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (139/256) 139 256 (2802423/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((27:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2838741/16777216) :=
  rpow_hi 27 (by norm_num) (69/128) 138 256 (2838741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-4412282579/5000000000) ≤ Real.cos (5431/2048) ∧ Real.cos (5431/2048) ≤ (-8824565157/10000000000)) ∧ ((2351969907/5000000000) ≤ Real.sin (5431/2048) ∧ Real.sin (5431/2048) ≤ (940787963/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (139/256) 139 256 (686907/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((28:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2783631/16777216) :=
  rpow_hi 28 (by norm_num) (69/128) 138 256 (2783631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-9999989141/10000000000) ≤ Real.cos (6437/2048) ∧ Real.cos (6437/2048) ≤ (-499999457/500000000)) ∧ ((-7368761/5000000000) ≤ Real.sin (6437/2048) ∧ Real.sin (6437/2048) ≤ (-14737521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (673943/4194304) ≤ (((29:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (139/256) 139 256 (673943/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((29:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1365735/8388608) :=
  rpow_hi 29 (by norm_num) (69/128) 138 256 (1365735/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-4443984221/5000000000) ≤ Real.cos (7409/2048) ∧ Real.cos (7409/2048) ≤ (-8887968441/10000000000)) ∧ ((-4583013963/10000000000) ≤ Real.sin (7409/2048) ∧ Real.sin (7409/2048) ≤ (-2291506981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (2646603/16777216) ≤ (((30:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (139/256) 139 256 (2646603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((30:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2682005/16777216) :=
  rpow_hi 30 (by norm_num) (69/128) 138 256 (2682005/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-47501129/80000000) ≤ Real.cos (8349/2048) ∧ Real.cos (8349/2048) ≤ (-1484410281/2500000000)) ∧ ((-8046391607/10000000000) ≤ Real.sin (8349/2048) ∧ Real.sin (8349/2048) ≤ (-4023195803/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (649975/4194304) ≤ (((31:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (139/256) 139 256 (649975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((31:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2635015/16777216) :=
  rpow_hi 31 (by norm_num) (69/128) 138 256 (2635015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-47556633/250000000) ≤ Real.cos (9259/2048) ∧ Real.cos (9259/2048) ≤ (-1902265319/10000000000)) ∧ ((-2454350559/2500000000) ≤ Real.sin (9259/2048) ∧ Real.sin (9259/2048) ≤ (-1963480447/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (1277733/8388608) ≤ (((32:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (139/256) 139 256 (1277733/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((32:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1295151/8388608) :=
  rpow_hi 32 (by norm_num) (69/128) 138 256 (1295151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((2369946287/10000000000) ≤ Real.cos (10141/2048) ∧ Real.cos (10141/2048) ≤ (148121643/625000000)) ∧ ((-9715109603/10000000000) ≤ Real.sin (10141/2048) ∧ Real.sin (10141/2048) ≤ (-4857554801/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (628281/4194304) ≤ (((33:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 33 (by norm_num) (139/256) 139 256 (628281/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((33:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2547689/16777216) :=
  rpow_hi 33 (by norm_num) (69/128) 138 256 (2547689/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((3052737231/5000000000) ≤ Real.cos (2749/512) ∧ Real.cos (2749/512) ≤ (6105474463/10000000000)) ∧ ((-494987301/625000000) ≤ Real.sin (2749/512) ∧ Real.sin (2749/512) ≤ (-1583959363/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (618179/4194304) ≤ (((34:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 34 (by norm_num) (139/256) 139 256 (618179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((34:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1253509/8388608) :=
  rpow_hi 34 (by norm_num) (69/128) 138 256 (1253509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((8735814389/10000000000) ≤ Real.cos (11827/2048) ∧ Real.cos (11827/2048) ≤ (873581439/1000000000)) ∧ ((-2433389969/5000000000) ≤ Real.sin (11827/2048) ∧ Real.sin (11827/2048) ≤ (-4866779937/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (1217051/8388608) ≤ (((35:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 35 (by norm_num) (139/256) 139 256 (1217051/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((35:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (617037/4194304) :=
  rpow_hi 35 (by norm_num) (69/128) 138 256 (617037/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((993537247/1000000000) ≤ Real.cos (12635/2048) ∧ Real.cos (12635/2048) ≤ (9935372471/10000000000)) ∧ ((-56753279/500000000) ≤ Real.sin (12635/2048) ∧ Real.sin (12635/2048) ≤ (-1135065579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (2397153/16777216) ≤ (((36:ℕ)):ℝ)^(-((139/256):ℝ)) :=
  rpow_lo 36 (by norm_num) (139/256) 139 256 (2397153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((36:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1215475/8388608) :=
  rpow_hi 36 (by norm_num) (69/128) 138 256 (1215475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((-4808918387/5000000000) ≤ Real.cos (3501/1024) ∧ Real.cos (3501/1024) ≤ (-9617836773/10000000000)) ∧ ((-85565763/312500000) ≤ Real.sin (3501/1024) ∧ Real.sin (3501/1024) ≤ (-547620883/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt199 : ((-9460199123/10000000000) ≤ Real.cos (2879/1024) ∧ Real.cos (2879/1024) ≤ (-4730099561/5000000000)) ∧ ((3241085089/10000000000) ≤ Real.sin (2879/1024) ∧ Real.sin (2879/1024) ≤ (324108509/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt200 : ((8498078003/10000000000) ≤ Real.cos (1137/2048) ∧ Real.cos (1137/2048) ≤ (2124519501/2500000000)) ∧ ((2635463443/5000000000) ≤ Real.sin (1137/2048) ∧ Real.sin (1137/2048) ≤ (5270926887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt201 : ((-107398339/125000000) ≤ Real.cos (3767/1024) ∧ Real.cos (3767/1024) ≤ (-8591867119/10000000000)) ∧ ((-1637319/3200000) ≤ Real.sin (3767/1024) ∧ Real.sin (3767/1024) ≤ (-2558310937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt202 : ((249652701/250000000) ≤ Real.cos (1595/256) ∧ Real.cos (1595/256) ≤ (9986108041/10000000000)) ∧ ((-263460719/5000000000) ≤ Real.sin (1595/256) ∧ Real.sin (1595/256) ≤ (-526921437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt203 : ((-318211883/625000000) ≤ Real.cos (4311/2048) ∧ Real.cos (4311/2048) ≤ (-5091390127/10000000000)) ∧ ((67240961/78125000) ≤ Real.sin (4311/2048) ∧ Real.sin (4311/2048) ≤ (8606843009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt204 : ((-841259737/1250000000) ≤ Real.cos (8139/2048) ∧ Real.cos (8139/2048) ≤ (-1346015579/2000000000)) ∧ ((-1479270787/2000000000) ≤ Real.sin (8139/2048) ∧ Real.sin (8139/2048) ≤ (-3698176967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt205 : ((493692093/625000000) ≤ Real.cos (2879/512) ∧ Real.cos (2879/512) ≤ (7899073489/10000000000)) ∧ ((-1226452413/2000000000) ≤ Real.sin (2879/512) ∧ Real.sin (2879/512) ≤ (-383266379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt206 : ((3431331329/5000000000) ≤ Real.cos (417/512) ∧ Real.cos (417/512) ≤ (6862662659/10000000000)) ∧ ((1454700811/2000000000) ≤ Real.sin (417/512) ∧ Real.sin (417/512) ≤ (909188007/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt207 : ((-1092098687/2000000000) ≤ Real.cos (275/128) ∧ Real.cos (275/128) ≤ (-2730246717/5000000000)) ∧ ((8377530151/10000000000) ≤ Real.sin (275/128) ∧ Real.sin (275/128) ≤ (1047191269/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt208 : ((-4873851631/5000000000) ≤ Real.cos (6895/2048) ∧ Real.cos (6895/2048) ≤ (-9747703261/10000000000)) ∧ ((-174383/781250) ≤ Real.sin (6895/2048) ∧ Real.sin (6895/2048) ≤ (-2232102399/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt209 : ((-89465787/400000000) ≤ Real.cos (9189/2048) ∧ Real.cos (9189/2048) ≤ (-1118322337/5000000000)) ∧ ((-1218332753/1250000000) ≤ Real.sin (9189/2048) ∧ Real.sin (9189/2048) ≤ (-9746662023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((453551237/625000000) ≤ Real.cos (5657/1024) ∧ Real.cos (5657/1024) ≤ (7256819793/10000000000)) ∧ ((-860037849/1250000000) ≤ Real.sin (5657/1024) ∧ Real.sin (5657/1024) ≤ (-6880302791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((2446613673/2500000000) ≤ Real.cos (53/256) ∧ Real.cos (53/256) ≤ (9786454693/10000000000)) ∧ ((1027777281/5000000000) ≤ Real.sin (53/256) ∧ Real.sin (53/256) ≤ (2055554563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((4443465951/10000000000) ≤ Real.cos (1137/1024) ∧ Real.cos (1137/1024) ≤ (138858311/312500000)) ∧ ((4479274783/5000000000) ≤ Real.sin (1137/1024) ∧ Real.sin (1137/1024) ≤ (8958549567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((-3785119013/10000000000) ≤ Real.cos (1003/512) ∧ Real.cos (1003/512) ≤ (-946279753/2500000000)) ∧ ((4627982121/5000000000) ≤ Real.sin (1003/512) ∧ Real.sin (1003/512) ≤ (9255964243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-463810539/500000000) ≤ Real.cos (2825/1024) ∧ Real.cos (2825/1024) ≤ (-9276210779/10000000000)) ∧ ((3735226041/10000000000) ≤ Real.sin (2825/1024) ∧ Real.sin (2825/1024) ≤ (1867613021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((-581788507/625000000) ≤ Real.cos (225/64) ∧ Real.cos (225/64) ≤ (-9308616111/10000000000)) ∧ ((-57089367/156250000) ≤ Real.sin (225/64) ∧ Real.sin (225/64) ≤ (-3653719487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((-2302250859/5000000000) ≤ Real.cos (8671/2048) ∧ Real.cos (8671/2048) ≤ (-4604501717/10000000000)) ∧ ((-8876855521/10000000000) ≤ Real.sin (8671/2048) ∧ Real.sin (8671/2048) ≤ (-55480347/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((2027005387/10000000000) ≤ Real.cos (10069/2048) ∧ Real.cos (10069/2048) ≤ (506751347/2500000000)) ∧ ((-9792407731/10000000000) ≤ Real.sin (10069/2048) ∧ Real.sin (10069/2048) ≤ (-979240773/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((7548872001/10000000000) ≤ Real.cos (11403/2048) ∧ Real.cos (11403/2048) ≤ (3774436001/5000000000)) ∧ ((-409909153/625000000) ≤ Real.sin (11403/2048) ∧ Real.sin (11403/2048) ≤ (-6558546447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((4978279681/5000000000) ≤ Real.cos (12677/2048) ∧ Real.cos (12677/2048) ≤ (9956559363/10000000000)) ∧ ((-931088427/10000000000) ≤ Real.sin (12677/2048) ∧ Real.sin (12677/2048) ≤ (-465544213/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((8764094751/10000000000) ≤ Real.cos (1029/2048) ∧ Real.cos (1029/2048) ≤ (273877961/312500000)) ∧ ((18811197/39062500) ≤ Real.sin (1029/2048) ∧ Real.sin (1029/2048) ≤ (4815666433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((4764192777/10000000000) ≤ Real.cos (275/256) ∧ Real.cos (275/256) ≤ (2382096389/5000000000)) ∧ ((4396091081/5000000000) ≤ Real.sin (275/256) ∧ Real.sin (275/256) ≤ (8792182163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-104453553/2000000000) ≤ Real.cos (831/512) ∧ Real.cos (831/512) ≤ (-130566941/2500000000)) ∧ ((4993176253/5000000000) ≤ Real.sin (831/512) ∧ Real.sin (831/512) ≤ (9986352507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-685626689/1250000000) ≤ Real.cos (2203/1024) ∧ Real.cos (2203/1024) ≤ (-5485013511/10000000000)) ∧ ((8361496683/10000000000) ≤ Real.sin (2203/1024) ∧ Real.sin (2203/1024) ≤ (2090374171/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-8863307067/10000000000) ≤ Real.cos (681/256) ∧ Real.cos (681/256) ≤ (-4431653533/5000000000)) ∧ ((2315263907/5000000000) ≤ Real.sin (681/256) ∧ Real.sin (681/256) ≤ (926105563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-236662783/250000000) ≤ Real.cos (2881/1024) ∧ Real.cos (2881/1024) ≤ (-9466511319/10000000000)) ∧ ((201412623/625000000) ≤ Real.sin (2881/1024) ∧ Real.sin (2881/1024) ≤ (3222601969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((1060648027/1250000000) ≤ Real.cos (571/1024) ∧ Real.cos (571/1024) ≤ (8485184217/10000000000)) ∧ ((5291658417/10000000000) ≤ Real.sin (571/1024) ∧ Real.sin (571/1024) ≤ (2645829209/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((-4289674887/5000000000) ≤ Real.cos (7539/2048) ∧ Real.cos (7539/2048) ≤ (-8579349773/10000000000)) ∧ ((-5137582843/10000000000) ≤ Real.sin (7539/2048) ∧ Real.sin (7539/2048) ≤ (-2568791421/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((9987608897/10000000000) ≤ Real.cos (6383/1024) ∧ Real.cos (6383/1024) ≤ (4993804449/5000000000)) ∧ ((-248831521/5000000000) ≤ Real.sin (6383/1024) ∧ Real.sin (6383/1024) ≤ (-497663041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-5120778251/10000000000) ≤ Real.cos (2159/1024) ∧ Real.cos (2159/1024) ≤ (-20483113/40000000)) ∧ ((1717878111/2000000000) ≤ Real.sin (2159/1024) ∧ Real.sin (2159/1024) ≤ (2147347639/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-3352379063/5000000000) ≤ Real.cos (4073/1024) ∧ Real.cos (4073/1024) ≤ (-10727613/16000000)) ∧ ((-3709656941/5000000000) ≤ Real.sin (4073/1024) ∧ Real.sin (4073/1024) ≤ (-7419313881/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((7919987187/10000000000) ≤ Real.cos (11523/2048) ∧ Real.cos (11523/2048) ≤ (1979996797/2500000000)) ∧ ((-6105227511/10000000000) ≤ Real.sin (11523/2048) ∧ Real.sin (11523/2048) ≤ (-610522751/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((6834198247/10000000000) ≤ Real.cos (419/512) ∧ Real.cos (419/512) ≤ (854274781/1250000000)) ∧ ((730025577/1000000000) ≤ Real.sin (419/512) ∧ Real.sin (419/512) ≤ (7300255771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-5497255909/10000000000) ≤ Real.cos (4409/2048) ∧ Real.cos (4409/2048) ≤ (-1374313977/2500000000)) ∧ ((8353453027/10000000000) ≤ Real.sin (4409/2048) ∧ Real.sin (4409/2048) ≤ (2088363257/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-1947781953/2000000000) ≤ Real.cos (6903/2048) ∧ Real.cos (6903/2048) ≤ (-2434727441/2500000000)) ∧ ((-7094257/31250000) ≤ Real.sin (6903/2048) ∧ Real.sin (6903/2048) ≤ (-2270162239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-438758241/2000000000) ≤ Real.cos (4599/1024) ∧ Real.cos (4599/1024) ≤ (-548447801/2500000000)) ∧ ((-2439099221/2500000000) ≤ Real.sin (4599/1024) ∧ Real.sin (4599/1024) ≤ (-9756396883/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((7286985329/10000000000) ≤ Real.cos (11323/2048) ∧ Real.cos (11323/2048) ≤ (728698533/1000000000)) ∧ ((-3424173069/5000000000) ≤ Real.sin (11323/2048) ∧ Real.sin (11323/2048) ≤ (-6848346137/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((391093081/400000000) ≤ Real.cos (433/2048) ∧ Real.cos (433/2048) ≤ (4888663513/5000000000)) ∧ ((131158841/625000000) ≤ Real.sin (433/2048) ∧ Real.sin (433/2048) ≤ (2098541457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((2202027273/5000000000) ≤ Real.cos (2283/2048) ∧ Real.cos (2283/2048) ≤ (4404054547/10000000000)) ∧ ((179559799/200000000) ≤ Real.sin (2283/2048) ∧ Real.sin (2283/2048) ≤ (8977989951/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-1912878979/5000000000) ≤ Real.cos (4021/2048) ∧ Real.cos (4021/2048) ≤ (-3825757957/10000000000)) ∧ ((9239241097/10000000000) ≤ Real.sin (4021/2048) ∧ Real.sin (4021/2048) ≤ (4619620549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-1858867707/2000000000) ≤ Real.cos (1415/512) ∧ Real.cos (1415/512) ≤ (-4647169267/5000000000)) ∧ ((230617981/625000000) ≤ Real.sin (1415/512) ∧ Real.sin (1415/512) ≤ (3689887697/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-9290664789/10000000000) ≤ Real.cos (3605/1024) ∧ Real.cos (3605/1024) ≤ (-2322666197/2500000000)) ∧ ((-1849563989/5000000000) ≤ Real.sin (3605/1024) ∧ Real.sin (3605/1024) ≤ (-3699127977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-228055149/500000000) ≤ Real.cos (8681/2048) ∧ Real.cos (8681/2048) ≤ (-4561102979/10000000000)) ∧ ((-889923253/1000000000) ≤ Real.sin (8681/2048) ∧ Real.sin (8681/2048) ≤ (-8899232529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((519892959/2500000000) ≤ Real.cos (315/64) ∧ Real.cos (315/64) ≤ (2079571837/10000000000)) ∧ ((-9781379299/10000000000) ≤ Real.sin (315/64) ∧ Real.sin (315/64) ≤ (-4890689649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((7580806037/10000000000) ≤ Real.cos (11413/2048) ∧ Real.cos (11413/2048) ≤ (3790403019/5000000000)) ∧ ((-1630402171/2500000000) ≤ Real.sin (11413/2048) ∧ Real.sin (11413/2048) ≤ (-6521608683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((1992283337/2000000000) ≤ Real.cos (793/128) ∧ Real.cos (793/128) ≤ (4980708343/5000000000)) ∧ ((-21939941/250000000) ≤ Real.sin (793/128) ∧ Real.sin (793/128) ≤ (-877597639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((1092262883/1250000000) ≤ Real.cos (65/128) ∧ Real.cos (65/128) ≤ (1747620613/2000000000)) ∧ ((4862669517/10000000000) ≤ Real.sin (65/128) ∧ Real.sin (65/128) ≤ (2431334759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((2360602789/5000000000) ≤ Real.cos (1105/1024) ∧ Real.cos (1105/1024) ≤ (4721205579/10000000000)) ∧ ((8815339919/10000000000) ≤ Real.sin (1105/1024) ∧ Real.sin (1105/1024) ≤ (110191749/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-575897609/10000000000) ≤ Real.cos (3335/2048) ∧ Real.cos (3335/2048) ≤ (-71987201/1250000000)) ∧ ((2495850831/2500000000) ≤ Real.sin (3335/2048) ∧ Real.sin (3335/2048) ≤ (399336133/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-5529844561/10000000000) ≤ Real.cos (4417/2048) ∧ Real.cos (4417/2048) ≤ (-69123057/125000000)) ∧ ((4165957847/5000000000) ≤ Real.sin (4417/2048) ∧ Real.sin (4417/2048) ≤ (1666383139/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-8890286763/10000000000) ≤ Real.cos (1365/512) ∧ Real.cos (1365/512) ≤ (-4445143381/5000000000)) ∧ ((4578515183/10000000000) ≤ Real.sin (1365/512) ∧ Real.sin (1365/512) ≤ (286157199/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp252 : (309879/2097152) ≤ (((33:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 33 (by norm_num) (35/64) 140 256 (309879/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((33:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2513129/16777216) :=
  rpow_hi 33 (by norm_num) (139/256) 139 256 (2513129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (304861/2097152) ≤ (((34:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 34 (by norm_num) (35/64) 140 256 (304861/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((34:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2472721/16777216) :=
  rpow_hi 34 (by norm_num) (139/256) 139 256 (2472721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (2400531/16777216) ≤ (((35:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 35 (by norm_num) (35/64) 140 256 (2400531/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (((35:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (2434107/16777216) :=
  rpow_hi 35 (by norm_num) (139/256) 139 256 (2434107/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (2363831/16777216) ≤ (((36:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 36 (by norm_num) (35/64) 140 256 (2363831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((36:ℕ)):ℝ)^(-((139/256):ℝ)) ≤ (1198579/8388608) :=
  rpow_hi 36 (by norm_num) (139/256) 139 256 (1198579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt260 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp261 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (141/256) 141 256 (5726485/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 140 256 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt263 : ((-9378259711/10000000000) ≤ Real.cos (1427/512) ∧ Real.cos (1427/512) ≤ (-937825971/1000000000)) ∧ ((433882271/1250000000) ≤ Real.sin (1427/512) ∧ Real.sin (1427/512) ≤ (3471058169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (141/256) 141 256 (9160735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 140 256 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt266 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp267 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (141/256) 141 256 (7818373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 140 256 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt269 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp270 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (141/256) 141 256 (1728543/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 140 256 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt272 : ((248936597/250000000) ≤ Real.cos (12679/2048) ∧ Real.cos (12679/2048) ≤ (9957463881/10000000000)) ∧ ((-460682391/5000000000) ≤ Real.sin (12679/2048) ∧ Real.sin (12679/2048) ≤ (-921364781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp273 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (141/256) 141 256 (3126789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 140 256 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt275 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp276 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (141/256) 141 256 (179517/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 140 256 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt278 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp279 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (141/256) 141 256 (5337215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 140 256 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt281 : ((3795175519/5000000000) ≤ Real.cos (1427/256) ∧ Real.cos (1427/256) ≤ (7590351039/10000000000)) ∧ ((-1302099399/2000000000) ≤ Real.sin (1427/256) ∧ Real.sin (1427/256) ≤ (-3255248497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp282 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (141/256) 141 256 (5001967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 140 256 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt284 : ((903298869/1250000000) ≤ Real.cos (1563/2048) ∧ Real.cos (1563/2048) ≤ (7226390953/10000000000)) ∧ ((3456127667/5000000000) ≤ Real.sin (1563/2048) ∧ Real.sin (1563/2048) ≤ (1382451067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp285 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (141/256) 141 256 (4719961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 140 256 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt287 : ((-312943593/625000000) ≤ Real.cos (4291/2048) ∧ Real.cos (4291/2048) ≤ (-5007097487/10000000000)) ∧ ((8656152421/10000000000) ≤ Real.sin (4291/2048) ∧ Real.sin (4291/2048) ≤ (4328076211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp288 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (141/256) 141 256 (4478577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 140 256 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt290 : ((-9855964747/10000000000) ≤ Real.cos (3391/1024) ∧ Real.cos (3391/1024) ≤ (-4927982373/5000000000)) ∧ ((-211392663/1250000000) ≤ Real.sin (3391/1024) ∧ Real.sin (3391/1024) ≤ (-1691141303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp291 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (141/256) 141 256 (4269007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 140 256 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt293 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp294 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (141/256) 141 256 (4084891/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 140 256 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt296 : ((6841454097/10000000000) ≤ Real.cos (5597/1024) ∧ Real.cos (5597/1024) ≤ (3420727049/5000000000)) ∧ ((-7293456371/10000000000) ≤ Real.sin (5597/1024) ∧ Real.sin (5597/1024) ≤ (-729345637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp297 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (141/256) 141 256 (1960757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 140 256 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt299 : ((2473225837/2500000000) ≤ Real.cos (75/512) ∧ Real.cos (75/512) ≤ (9892903349/10000000000)) ∧ ((729805339/5000000000) ≤ Real.sin (75/512) ∧ Real.sin (75/512) ≤ (1459610679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp300 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (141/256) 141 256 (943823/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 140 256 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt302 : ((199434887/400000000) ≤ Real.cos (537/512) ∧ Real.cos (537/512) ≤ (311617011/625000000)) ∧ ((866839539/1000000000) ≤ Real.sin (537/512) ∧ Real.sin (537/512) ≤ (8668395391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp303 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (141/256) 141 256 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 140 256 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt305 : ((-399372611/1250000000) ≤ Real.cos (3883/2048) ∧ Real.cos (3883/2048) ≤ (-3194980887/10000000000)) ∧ ((9475869201/10000000000) ≤ Real.sin (3883/2048) ∧ Real.sin (3883/2048) ≤ (4737934601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp306 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (141/256) 141 256 (3523801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 140 256 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt308 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp309 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (141/256) 141 256 (1707297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 140 256 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt311 : ((-952758911/1000000000) ≤ Real.cos (3533/1024) ∧ Real.cos (3533/1024) ≤ (-9527589109/10000000000)) ∧ ((-3037276043/10000000000) ≤ Real.sin (3533/1024) ∧ Real.sin (3533/1024) ≤ (-1518638021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp312 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (141/256) 141 256 (3314409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 140 256 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt314 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp315 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (141/256) 141 256 (1611041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 140 256 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt317 : ((170383077/1250000000) ≤ Real.cos (9931/2048) ∧ Real.cos (9931/2048) ≤ (1363064617/10000000000)) ∧ ((-1238333399/1250000000) ≤ Real.sin (9931/2048) ∧ Real.sin (9931/2048) ≤ (-9906667191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp318 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (141/256) 141 256 (3136649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 140 256 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt320 : ((3539902161/5000000000) ≤ Real.cos (5631/1024) ∧ Real.cos (5631/1024) ≤ (7079804323/10000000000)) ∧ ((-3531160247/5000000000) ≤ Real.sin (5631/1024) ∧ Real.sin (5631/1024) ≤ (-7062320493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp321 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (141/256) 141 256 (1528651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((22:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1547223/8388608) :=
  rpow_hi 22 (by norm_num) (35/64) 140 256 (1547223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt323 : ((4933669151/5000000000) ≤ Real.cos (6267/1024) ∧ Real.cos (6267/1024) ≤ (9867338303/10000000000)) ∧ ((-324692767/2000000000) ≤ Real.sin (6267/1024) ∧ Real.sin (6267/1024) ≤ (-811731917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp324 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (141/256) 141 256 (1491679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (((23:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (94379/524288) :=
  rpow_hi 23 (by norm_num) (35/64) 140 256 (94379/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt326 : ((2270190529/2500000000) ≤ Real.cos (885/2048) ∧ Real.cos (885/2048) ≤ (9080762117/10000000000)) ∧ ((4188049591/10000000000) ≤ Real.sin (885/2048) ∧ Real.sin (885/2048) ≤ (523506199/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp327 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (141/256) 141 256 (1457119/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp328 : (((24:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2950647/16777216) :=
  rpow_hi 24 (by norm_num) (35/64) 140 256 (2950647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt329 : ((5382463251/10000000000) ≤ Real.cos (2053/2048) ∧ Real.cos (2053/2048) ≤ (1345615813/2500000000)) ∧ ((8427875731/10000000000) ≤ Real.sin (2053/2048) ∧ Real.sin (2053/2048) ≤ (2106968933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp330 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (141/256) 141 256 (1424723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp331 : (((25:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2885505/16777216) :=
  rpow_hi 25 (by norm_num) (35/64) 140 256 (2885505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt332 : ((-2412955471/2500000000) ≤ Real.cos (109/32) ∧ Real.cos (109/32) ≤ (-9651821883/10000000000)) ∧ ((-653946401/2500000000) ≤ Real.sin (109/32) ∧ Real.sin (109/32) ≤ (-2615785603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt333 : ((-75120551/80000000) ≤ Real.cos (5715/2048) ∧ Real.cos (5715/2048) ≤ (-4695034437/5000000000)) ∧ ((859745839/2500000000) ≤ Real.sin (5715/2048) ∧ Real.sin (5715/2048) ≤ (3438983357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt334 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt335 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt336 : ((9962691541/10000000000) ≤ Real.cos (12691/2048) ∧ Real.cos (12691/2048) ≤ (4981345771/5000000000)) ∧ ((-172600957/2000000000) ≤ Real.sin (12691/2048) ∧ Real.sin (12691/2048) ≤ (-53937799/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt337 : ((-1193213727/2500000000) ≤ Real.cos (1059/512) ∧ Real.cos (1059/512) ≤ (-4772854907/10000000000)) ∧ ((8787482917/10000000000) ≤ Real.sin (1059/512) ∧ Real.sin (1059/512) ≤ (4393741459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt338 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt339 : ((238682229/312500000) ≤ Real.cos (11431/2048) ∧ Real.cos (11431/2048) ≤ (7637831329/10000000000)) ∧ ((-1613682369/2500000000) ≤ Real.sin (11431/2048) ∧ Real.sin (11431/2048) ≤ (-258189179/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt340 : ((448260561/625000000) ≤ Real.cos (1579/2048) ∧ Real.cos (1579/2048) ≤ (7172168977/10000000000)) ∧ ((3484249997/5000000000) ≤ Real.sin (1579/2048) ∧ Real.sin (1579/2048) ≤ (1393699999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt341 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt342 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt343 : ((-1352500301/5000000000) ≤ Real.cos (4545/1024) ∧ Real.cos (4545/1024) ≤ (-2705000601/10000000000)) ∧ ((-481359979/500000000) ≤ Real.sin (4545/1024) ∧ Real.sin (4545/1024) ≤ (-9627199579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt344 : ((6901759091/10000000000) ≤ Real.cos (11211/2048) ∧ Real.cos (11211/2048) ≤ (1725439773/2500000000)) ∧ ((-361820817/500000000) ≤ Real.sin (11211/2048) ∧ Real.sin (11211/2048) ≤ (-7236416339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt345 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt346 : ((981898703/2000000000) ≤ Real.cos (1083/1024) ∧ Real.cos (1083/1024) ≤ (1227373379/2500000000)) ∧ ((2177970291/2500000000) ≤ Real.sin (1083/1024) ∧ Real.sin (1083/1024) ≤ (1742376233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt347 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt348 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt349 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt350 : ((-2551919559/5000000000) ≤ Real.cos (4277/1024) ∧ Real.cos (4277/1024) ≤ (-5103839117/10000000000)) ∧ ((-8599466627/10000000000) ≤ Real.sin (4277/1024) ∧ Real.sin (4277/1024) ≤ (-4299733313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt351 : ((9123393/62500000) ≤ Real.cos (9951/2048) ∧ Real.cos (9951/2048) ≤ (1459742881/10000000000)) ∧ ((-9892883843/10000000000) ≤ Real.sin (9951/2048) ∧ Real.sin (9951/2048) ≤ (-4946441921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt352 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt353 : ((4518670809/5000000000) ≤ Real.cos (453/1024) ∧ Real.cos (453/1024) ≤ (9037341619/10000000000)) ∧ ((2140470537/5000000000) ≤ Real.sin (453/1024) ∧ Real.sin (453/1024) ≤ (171237643/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt354 : ((264581031/500000000) ≤ Real.cos (2075/2048) ∧ Real.cos (2075/2048) ≤ (5291620621/10000000000)) ∧ ((8485207787/10000000000) ≤ Real.sin (2075/2048) ∧ Real.sin (2075/2048) ≤ (2121301947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt355 : ((19522031/2000000000) ≤ Real.cos (3197/2048) ∧ Real.cos (3197/2048) ≤ (24402539/2500000000)) ∧ ((9999523601/10000000000) ≤ Real.sin (3197/2048) ∧ Real.sin (3197/2048) ≤ (4999761801/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp356 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (141/256) 141 256 (348569/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp357 : (((26:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2824273/16777216) :=
  rpow_hi 26 (by norm_num) (35/64) 140 256 (2824273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp358 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 142 256 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp359 : (((2:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (11452975/16777216) :=
  rpow_hi 2 (by norm_num) (141/256) 141 256 (11452975/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp360 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 142 256 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp361 : (((3:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2290185/4194304) :=
  rpow_hi 3 (by norm_num) (141/256) 141 256 (2290185/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp362 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 142 256 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp363 : (((4:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3909189/8388608) :=
  rpow_hi 4 (by norm_num) (141/256) 141 256 (3909189/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp364 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 142 256 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp365 : (((5:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6914177/16777216) :=
  rpow_hi 5 (by norm_num) (141/256) 141 256 (6914177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp366 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 142 256 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp367 : (((6:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6253583/16777216) :=
  rpow_hi 6 (by norm_num) (141/256) 141 256 (6253583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp368 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 142 256 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp369 : (((7:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (5744549/16777216) :=
  rpow_hi 7 (by norm_num) (141/256) 141 256 (5744549/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp370 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 142 256 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp371 : (((8:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1334305/4194304) :=
  rpow_hi 8 (by norm_num) (141/256) 141 256 (1334305/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp372 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 142 256 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp373 : (((9:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1250493/4194304) :=
  rpow_hi 9 (by norm_num) (141/256) 141 256 (1250493/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp374 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 142 256 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp375 : (((10:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2359983/8388608) :=
  rpow_hi 10 (by norm_num) (141/256) 141 256 (2359983/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp376 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 142 256 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp377 : (((11:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2239291/8388608) :=
  rpow_hi 11 (by norm_num) (141/256) 141 256 (2239291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp378 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 142 256 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp379 : (((12:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1067253/4194304) :=
  rpow_hi 12 (by norm_num) (141/256) 141 256 (1067253/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp380 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 142 256 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp381 : (((13:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (127653/524288) :=
  rpow_hi 13 (by norm_num) (141/256) 141 256 (127653/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp382 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 142 256 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp383 : (((14:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3921519/16777216) :=
  rpow_hi 14 (by norm_num) (141/256) 141 256 (3921519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp384 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 142 256 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp385 : (((15:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3775297/16777216) :=
  rpow_hi 15 (by norm_num) (141/256) 141 256 (3775297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp386 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 142 256 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp387 : (((16:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (56929/262144) :=
  rpow_hi 16 (by norm_num) (141/256) 141 256 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp388 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 142 256 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp389 : (((17:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1761903/8388608) :=
  rpow_hi 17 (by norm_num) (141/256) 141 256 (1761903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp390 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 142 256 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp391 : (((18:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3414599/16777216) :=
  rpow_hi 18 (by norm_num) (141/256) 141 256 (3414599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp392 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 142 256 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp393 : (((19:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1657207/8388608) :=
  rpow_hi 19 (by norm_num) (141/256) 141 256 (1657207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp394 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 142 256 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp395 : (((20:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3222087/16777216) :=
  rpow_hi 20 (by norm_num) (141/256) 141 256 (3222087/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp396 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 142 256 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp397 : (((21:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1568327/8388608) :=
  rpow_hi 21 (by norm_num) (141/256) 141 256 (1568327/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp398 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (71/128) 142 256 (3020609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp399 : (((22:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3057307/16777216) :=
  rpow_hi 22 (by norm_num) (141/256) 141 256 (3057307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp400 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (71/128) 142 256 (2947041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp401 : (((23:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2983363/16777216) :=
  rpow_hi 23 (by norm_num) (141/256) 141 256 (2983363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp402 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (71/128) 142 256 (719571/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp403 : (((24:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2914243/16777216) :=
  rpow_hi 24 (by norm_num) (141/256) 141 256 (2914243/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3305456887/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1647085113/2500000000) := imul_px (-3305456887/5000000000) (-1647085113/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1861899567/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-460035901/2500000000) := imul_px (-1861899567/10000000000) (-460035901/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1694543113/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (852914887/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1861899567/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-460035901/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5201916683/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-646621531/1250000000) := imul_px (-5201916683/10000000000) (-646621531/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (180068899/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (365510867/2000000000) := imul_nn (180068899/1000000000) (365510867/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1812830457/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-17613127/100000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-61210577/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-12589269/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1997374017/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4028753143/10000000000) := imul_nn (1997374017/5000000000) (4028753143/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1214212311/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (492359767/2000000000) := imul_nn (1214212311/5000000000) (492359767/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2181917577/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2267440443/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (473442809/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1224604783/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3611146919/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-447113131/1250000000) := imul_px (-3611146919/10000000000) (-447113131/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-105598841/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1039422791/5000000000) := imul_px (-105598841/500000000) (-1039422791/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-714614671/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-261892921/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (10209489/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (23147749/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (234089017/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3773204797/10000000000) := imul_nn (234089017/625000000) (3773204797/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-7793633/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-22476217/1000000000) := imul_px (-7793633/312500000) (-22476217/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (231619493/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (76991881/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5840969/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (72800907/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-349324139/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-856440943/5000000000) := imul_px (-349324139/2000000000) (-856440943/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (186443437/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (377223197/1250000000) := imul_nn (186443437/625000000) (377223197/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (113914847/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (375429153/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2988935961/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (316338739/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2212275311/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2177814939/10000000000) := imul_px (-2212275311/10000000000) (-2177814939/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-593398577/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2338960051/10000000000) := imul_px (-593398577/2500000000) (-2338960051/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-410675269/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1426956633/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (615341653/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (824427339/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (468964913/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2378956931/10000000000) := imul_nn (468964913/2000000000) (2378956931/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-59341239/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1865380189/10000000000) := imul_px (-59341239/312500000) (-1865380189/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (702123489/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (476000149/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-256715599/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-20819057/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (983683401/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (80035771/400000000) := imul_nn (983683401/5000000000) (80035771/400000000) hp10 hc10 (by norm_num)
  have hi10 : (2031324143/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2064938299/10000000000) := imul_nn (2031324143/10000000000) (2064938299/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2669490291/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2952894573/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (186936537/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1023985449/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-73160697/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-715573217/5000000000) := imul_px (-73160697/500000000) (-715573217/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2271440243/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2304593113/10000000000) := imul_nn (2271440243/10000000000) (2304593113/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1206276351/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1521748139/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3019186391/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1664289281/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2539518637/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2510298583/10000000000) := imul_px (-2539518637/10000000000) (-2510298583/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-110602351/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-525839023/10000000000) := imul_px (-110602351/2000000000) (-525839023/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-666621143/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-247137611/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (616543659/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2802739539/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-601369103/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-287421351/5000000000) := imul_px (-601369103/10000000000) (-287421351/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1207640077/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2386148837/10000000000) := imul_px (-1207640077/5000000000) (-2386148837/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1934611389/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-781696573/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (25447241/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (208295351/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (336310807/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (857002947/5000000000) := imul_nn (336310807/2000000000) (857002947/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1675408043/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1643007153/10000000000) := imul_px (-1675408043/10000000000) (-1643007153/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-126528677/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (37653187/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1624513561/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1226416451/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (557658987/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2258403967/10000000000) := imul_nn (557658987/2500000000) (2258403967/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (105592953/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (89522529/2000000000) := imul_nn (105592953/2500000000) (89522529/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (988789297/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (481803343/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1202141749/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-389401903/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (3992041/40000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (10271283/100000000) := imul_nn (3992041/40000000) (10271283/100000000) hp16 hc16 (by norm_num)
  have hi16 : (243253993/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1976662077/10000000000) := imul_nn (243253993/1250000000) (1976662077/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (743897211/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (687229003/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (148778039/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1197858271/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-394673543/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-761555623/10000000000) := imul_px (-394673543/5000000000) (-761555623/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1975041379/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (40091403/200000000) := imul_nn (1975041379/10000000000) (40091403/200000000) hp17 hs17 (by norm_num)
  have hS17 : (1093120879/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (167161837/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1359465787/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3202428421/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-192182687/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1892443819/10000000000) := imul_px (-192182687/1000000000) (-1892443819/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (98901267/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (163769973/2000000000) := imul_nn (98901267/1250000000) (163769973/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (33051861/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (782145573/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (351014171/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2010639143/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1897699459/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1868850647/10000000000) := imul_px (-1897699459/10000000000) (-1868850647/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-14319933/200000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-688705887/10000000000) := imul_px (-14319933/200000000) (-688705887/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1633284571/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-543352537/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (139707253/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3332572399/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-472291021/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-458087039/5000000000) := imul_px (-472291021/5000000000) (-458087039/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-866883441/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1704151461/10000000000) := imul_px (-866883441/5000000000) (-1704151461/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2577866613/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-125179947/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (530189089/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (814210469/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (42646859/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (364887187/10000000000) := imul_nn (42646859/1250000000) (364887187/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1883231919/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-185727951/1000000000) := imul_px (-1883231919/10000000000) (-185727951/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2236691741/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-327598393/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-822853741/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-57214643/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1363679971/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1393540803/10000000000) := imul_nn (1363679971/10000000000) (1393540803/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1256999789/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-613669619/5000000000) := imul_px (-1256999789/10000000000) (-613669619/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-87301177/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-122225581/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-207985353/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-145619781/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1787914249/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1812109779/10000000000) := imul_nn (1787914249/10000000000) (1812109779/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-21197207/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-95262857/5000000000) := imul_px (-21197207/1000000000) (-95262857/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (914902479/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1567658617/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1432391/6250000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-411680881/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364227215334578743607/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (364227215334578743607/8192000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (502297/1048576) (513511/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (31/64) (5607/1048576) (by norm_num) hx24
  have hc24r : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8874561331/10000000000) := cos_encl2 _ (31/64) (isub (110307941/125000000) (8874561331/10000000000) (imul_nn (1769907009/2000000000) (4424830783/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-4979953/2000000000) (4979953/2000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1175968709/2500000000) := sin_encl2 _ (31/64) (iadd (2304582761/5000000000) (1175968709/2500000000) (imul_nn (1164121723/2500000000) (2328276733/5000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-4732137/1000000000) (4732137/1000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8874561331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1175968709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (62080239/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1580285809/10000000000) := imul_nn (62080239/400000000) (1580285809/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (202655753/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (837615109/10000000000) := imul_nn (202655753/2500000000) (837615109/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1233454227/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1573972213/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-370300647/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-161821683/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46113212707570201049/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (46113212707570201049/1024000000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1101143/1048576) (1112745/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1081/1024) (5801/1048576) (by norm_num) hx25
  have hc25r : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974642827/10000000000) := cos_encl2 _ (1081/1024) (isub (4878280849/10000000000) (4974642827/10000000000) (imul_nn (2463212071/5000000000) (2463249767/5000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-48143293/10000000000) (48143293/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10911913/12500000) := sin_encl2 _ (1081/1024) (iadd (2168721957/2500000000) (10911913/12500000) (imul_nn (135970977/156250000) (87022757/100000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-272547/100000000) (272547/100000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4974642827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (10911913/12500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (52438227/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (866412279/10000000000) := imul_nn (52438227/625000000) (866412279/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1491987039/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (760192499/5000000000) := imul_nn (1491987039/10000000000) (760192499/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (1652960043/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (802871341/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (10784451/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (711276583/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2860447/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (373400669932919683959/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186744319269828811777/4096000000000000000) := imul_nn (373400669932919683959/8192000000000000000) (186744319269828811777/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1676065/1048576) (1687775/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3285/2048) (5855/1048576) (by norm_num) hx26
  have hc26r : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-138101371/5000000000) := cos_encl2 _ (3285/2048) (isub (-387821613/10000000000) (-138101371/5000000000) (imul_py (-166007383/5000000000) (-332009589/10000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55806847/10000000000) (55806847/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998170341/5000000000) := sin_encl2 _ (3285/2048) (iadd (999247709/1000000000) (4998170341/5000000000) (imul_nn (4997165491/5000000000) (999448679/1000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-463473/2500000000) (463473/2500000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-138101371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998170341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-33061003/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-11623957/2500000000) := imul_px (-33061003/5000000000) (-11623957/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (841064253/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (13634683/80000000) := imul_nn (841064253/5000000000) (13634683/80000000) hp26 hs26 (by norm_num)
  have hS26 : (10124369/31250000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3967860877/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1692912957/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1207805979/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (700607/4194304) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (47215746962756228761/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188907481648821710593/4096000000000000000) := imul_nn (47215746962756228761/1024000000000000000) (188907481648821710593/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1115069/524288) (1120835/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4367/2048) (2883/524288) (by norm_num) hx27
  have hc27r : (-1342836457/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10556351/20000000) := cos_encl2 _ (4367/2048) (isub (-1342836457/2500000000) (-10556351/20000000) (imul_py (-5324800917/10000000000) (-5324720411/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-46544911/10000000000) (46544911/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (337400673/400000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8493705747/10000000000) := sin_encl2 _ (4367/2048) (iadd (337400673/400000000) (8493705747/10000000000) (imul_nn (8464297299/10000000000) (8464425273/10000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-14640237/5000000000) (14640237/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1342836457/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-10556351/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (337400673/400000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8493705747/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-89721739/1000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-43518747/500000000) := imul_px (-89721739/1000000000) (-43518747/500000000) hp27 hc27 (by norm_num)
  have hi27 : (347735087/2500000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1418769289/10000000000) := imul_nn (347735087/2500000000) (1418769289/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (234258069/1000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3097485937/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (616770661/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3834381247/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2747633/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (190946981148770593303/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23873995738720469121/512000000000000000) := imul_nn (190946981148770593303/4096000000000000000) (23873995738720469121/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (345455/131072) (346897/131072) hx28r (by norm_num)
  have hd28 := dtrig _ (5409/2048) (721/131072) (by norm_num) hx28
  have hc28r : (-351996869/400000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2186749573/2500000000) := cos_encl2 _ (5409/2048) (isub (-351996869/400000000) (-2186749573/2500000000) (imul_py (-4386763189/5000000000) (-8773393639/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-26395347/10000000000) (26395347/10000000000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (593765971/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4846723081/10000000000) := sin_encl2 _ (5409/2048) (iadd (593765971/1250000000) (4846723081/10000000000) (imul_nn (38387113/80000000) (1199615431/2500000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-48261357/10000000000) (48261357/10000000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-351996869/400000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2186749573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (593765971/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (4846723081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-360294511/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-141398253/1000000000) := imul_px (-360294511/2500000000) (-141398253/1000000000) hp28 hc28 (by norm_num)
  have hi28 : (95984323/1250000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (31750241/400000000) := imul_nn (95984323/1250000000) (31750241/400000000) hp28 hs28 (by norm_num)
  have hS28 : (450701323/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1683503407/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3851727889/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (578517159/1250000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2695777/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (48239459148393925937/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (1544026360699090983/32768000000000000) := imul_nn (48239459148393925937/1024000000000000000) (1544026360699090983/32768000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3278419/1048576) (3290541/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (6415/2048) (6061/1048576) (by norm_num) hx29
  have hc29r : (-10000106213/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999433853/5000000000) := cos_encl2 _ (6415/2048) (isub (-10000106213/10000000000) (-4999433853/5000000000) (imul_py (-2499892621/2500000000) (-1999880687/2000000000) pt81.1 hd29.1 (by norm_num)) (imul_px (-535729/10000000000) (535729/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (17440877/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (7524137/500000000) := sin_encl2 _ (6415/2048) (iadd (17440877/5000000000) (7524137/500000000) (imul_nn (362037/39062500) (46341511/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-28899859/5000000000) (28899859/5000000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-10000106213/10000000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-4999433853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (17440877/5000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (7524137/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-401706343/2500000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-396407209/2500000000) := imul_px (-401706343/2500000000) (-396407209/2500000000) hp29 hc29 (by norm_num)
  have hi29 : (5531577/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (6044923/2500000000) := imul_nn (5531577/10000000000) (6044923/2500000000) hp29 hs29 (by norm_num)
  have hS29 : (-352711363/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (97874571/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1928629733/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (1163079241/2500000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2611673/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (165413/1048576) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (389801028320046179863/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (194946430324781438069/4096000000000000000) := imul_nn (389801028320046179863/8192000000000000000) (194946430324781438069/4096000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3775745/1048576) (3787519/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (3693/1024) (5887/1048576) (by norm_num) hx30
  have hc30r : (-560252787/625000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8913567071/10000000000) := cos_encl2 _ (3693/1024) (isub (-560252787/625000000) (-8913567071/10000000000) (imul_py (-8938876271/10000000000) (-279335481/312500000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-25168321/10000000000) (25168321/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4533096361/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2216327493/5000000000) := sin_encl2 _ (3693/1024) (iadd (-4533096361/10000000000) (-2216327493/5000000000) (imul_py (-4482911/10000000) (-4482840347/10000000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-50185361/10000000000) (50185361/10000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-560252787/625000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-8913567071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4533096361/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2216327493/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-707039599/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-277511149/2000000000) := imul_px (-707039599/5000000000) (-277511149/2000000000) hp30 hc30 (by norm_num)
  have hi30 : (-715096539/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-690021833/10000000000) := imul_px (-715096539/10000000000) (-690021833/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-529875481/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-644840587/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3142162927/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3962295131/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1282629/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2599905/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31r : (393558971544320594793/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (6150807643735212913/128000000000000000) := imul_nn (393558971544320594793/8192000000000000000) (6150807643735212913/128000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (2128381/524288) (2134531/524288) hx31r (by norm_num)
  have hd31 := dtrig _ (4163/1024) (3075/524288) (by norm_num) hx31
  have hc31r : (-3037214171/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1196145413/2000000000) := cos_encl2 _ (4163/1024) (isub (-3037214171/5000000000) (-1196145413/2000000000) (imul_py (-6027629541/10000000000) (-3013762933/5000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-46798801/10000000000) (46798801/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-4007277867/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7943713227/10000000000) := sin_encl2 _ (4163/1024) (iadd (-4007277867/5000000000) (-7943713227/10000000000) (imul_py (-7979203101/10000000000) (-398953293/500000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-35352633/10000000000) (35352633/10000000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-3037214171/5000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-1196145413/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-4007277867/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-7943713227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-470666189/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-457230447/5000000000) := imul_px (-470666189/5000000000) (-457230447/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-620993481/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-607302007/5000000000) := imul_px (-620993481/5000000000) (-607302007/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1530417151/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-551035517/2500000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (380035193/2000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2747691117/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2521103/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2555471/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32r : (397197594612059664853/8192000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (198645584740823652393/4096000000000000000) := imul_nn (397197594612059664853/8192000000000000000) (198645584740823652393/4096000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4722141/1048576) (4734499/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (9235/2048) (6179/1048576) (by norm_num) hx32
  have hc32r : (-2074895953/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1959428527/10000000000) := cos_encl2 _ (9235/2048) (isub (-2074895953/10000000000) (-1959428527/10000000000) (imul_py (-252147469/1250000000) (-252143091/1250000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-57716201/10000000000) (57716201/10000000000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-9806323219/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2445594919/2500000000) := sin_encl2 _ (9235/2048) (iadd (-9806323219/10000000000) (-2445594919/2500000000) (imul_py (-391777459/400000000) (-489713321/500000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-1485843/1250000000) (1485843/1250000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-2074895953/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1959428527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-9806323219/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-2445594919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-7901097/250000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-73610561/2500000000) := imul_px (-7901097/250000000) (-73610561/2500000000) hp32 hc32 (by norm_num)
  have hi32 : (-373419741/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1469992801/10000000000) := imul_px (-373419741/2500000000) (-1469992801/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-1688439091/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-312323039/1250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (406497001/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (319424579/2500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (141521377/1250000000) (1543338857/10000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (1137387739/2000000000) (17879354097/10000000000) hT hI32 (by norm_num)
  have e3 := icmul (-7901097/7812500) (-73610561/78125000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-3294294449/10000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (5000270573/5000000000) := iadd (-3294294449/10000000000) (5000270573/5000000000) (iadd (6819109711/10000000000) (9711346477/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-47254034853/10000000000) (-34955475127/10000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-583948059/10000000000) (-184193953/10000000000) hM hI32 (by norm_num)
  have f3 := icmul (-373419741/78125000) (-1469992801/312500000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (-7517817/2500000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (671309989/500000000) := isub (-7517817/2500000000) (671309989/500000000) (isub (-470698409/100000000) (-8592881767/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (133419141/10000000000) (14444193/1000000000) hM hr32 (by norm_num)
  have u2 := imul_px (-5225414867/2500000000) (-20565364373/10000000000) hT hi32 (by norm_num)
  have hY := iadd (-20768240327/10000000000) (-20420922443/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4422531023/10000000000) (-205964003/500000000) hT hr32 (by norm_num)
  have v2 := imul_nx (666090487/10000000000) (136531593/2000000000) hM hi32 (by norm_num)
  have hYI := isub (-1276297247/2500000000) (-4785370547/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-980327060521/5000000000) (-15677542001/80000000) hm hsq (by norm_num)
  have hwi := imul_nn (12022752761/10000000000) (13118820191/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (57701633089/10000000000) (7745659197/1250000000) hw hr32 (by norm_num)
  have g2 := imul_px (-122470661/625000000) (-220917/1250000) hwi hi32 (by norm_num)
  have hZ := iadd (55742102513/10000000000) (7524742197/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-103653071/2500000000) (-35400063/1000000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (57614684697/2000000000) (292858781629/10000000000) hw hi32 (by norm_num)
  have hZI := isub (-293273393913/10000000000) (-57685484823/2000000000) g3 g4 (by norm_num)
  have hPR2 : (7061328497/10000000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (20541426773/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (199860151/1250000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (15227681191/10000000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7061328497/10000000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (199860151/1250000000)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 32 σ t (139/256) (35/64) (57317/4096) (2555471/16777216) (7061328497/10000000000) (199860151/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3312063611/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3300906001/5000000000) := imul_px (-3312063611/5000000000) (-3300906001/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-470625397/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1861878361/10000000000) := imul_px (-470625397/2500000000) (-1861878361/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1687936389/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1699093999/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-470625397/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1861878361/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1307684819/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5201161309/10000000000) := imul_px (-1307684819/2500000000) (-5201161309/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1789852991/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (454590571/2500000000) := imul_nn (1789852991/10000000000) (454590571/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-927433249/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1802973311/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-92648597/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-43516077/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (801202973/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (252460519/625000000) := imul_nn (801202973/2000000000) (252460519/625000000) hp4 hc4 (by norm_num)
  have hi4 : (614998213/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (155761527/625000000) := imul_nn (614998213/2500000000) (155761527/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2151148367/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2236394993/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (473468851/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (489733671/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-905676069/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3587925989/10000000000) := imul_px (-905676069/2500000000) (-3587925989/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2144962067/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-527770371/2500000000) := imul_px (-2144962067/10000000000) (-527770371/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1471555909/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-337882749/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (55595547/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (337586871/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3773116693/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1900493317/5000000000) := imul_nn (3773116693/10000000000) (1900493317/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-28632797/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-204055763/10000000000) := imul_px (-28632797/1250000000) (-204055763/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (143847549/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1224727819/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-1670047/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (33382777/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt108.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-111285491/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-873291573/5000000000) := imul_px (-111285491/625000000) (-873291573/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2993871793/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (605765349/2000000000) := imul_nn (2993871793/10000000000) (605765349/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (16281029/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (175718123/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (597438321/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3162357853/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2213974337/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1089670629/5000000000) := imul_px (-2213974337/10000000000) (-1089670629/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1203995331/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2373141811/10000000000) := imul_px (-1203995331/5000000000) (-2373141811/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1692981409/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-738234383/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (579200943/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (394608021/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1189363389/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1206726423/5000000000) := imul_nn (1189363389/5000000000) (1206726423/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1897962787/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-5824341/31250000) := imul_px (-1897962787/10000000000) (-5824341/31250000) hp9 hs9 (by norm_num)
  have hS9 : (685745369/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11712301/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-329690461/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-537286539/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1968584613/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2003120013/10000000000) := imul_nn (1968584613/10000000000) (2003120013/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2064898347/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (524882623/2500000000) := imul_nn (2064898347/10000000000) (524882623/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1327164991/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2940104093/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (746136503/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (512478707/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-59809169/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1462367211/10000000000) := imul_px (-59809169/400000000) (-1462367211/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2281181197/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2314952509/10000000000) := imul_nn (2281181197/10000000000) (2314952509/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1159100757/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (738868441/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (30273177/100000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3339909923/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt123.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-639921827/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2530169843/10000000000) := imul_px (-639921827/2500000000) (-2530169843/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-144837391/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-13807743/250000000) := imul_px (-144837391/2500000000) (-13807743/250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1400586551/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1052432961/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (305996017/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2787600203/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-117513713/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-56019367/1000000000) := imul_px (-117513713/2000000000) (-56019367/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1222236661/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2414996693/10000000000) := imul_px (-1222236661/5000000000) (-2414996693/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-497038779/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1612626631/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1747407/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (37260351/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1713487663/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1746592423/10000000000) := imul_nn (1713487663/10000000000) (1746592423/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1677773949/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1644747629/10000000000) := imul_px (-1677773949/10000000000) (-1644747629/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-274667453/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4186431/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-334855827/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1272144119/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt132.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1125195827/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (455697329/2000000000) := imul_nn (1125195827/5000000000) (455697329/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (223481189/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (94422101/2000000000) := imul_nn (223481189/5000000000) (94422101/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1975724201/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2412452437/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1227316757/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-400016807/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (990413537/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (20398059/200000000) := imul_nn (990413537/10000000000) (20398059/200000000) hp16 hc16 (by norm_num)
  have hi16 : (1976624833/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2007604329/10000000000) := imul_nn (1976624833/10000000000) (2007604329/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1483068869/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3432355387/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (187327019/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (241514143/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt138.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-10211893/125000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-788474023/10000000000) := imul_px (-10211893/125000000) (-788474023/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1989563283/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (504904077/2500000000) := imul_nn (1989563283/10000000000) (504904077/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1074593149/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (660970341/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2738871359/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3227187023/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt141.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt141.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt141.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt141.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-390300831/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-240223843/1250000000) := imul_px (-390300831/2000000000) (-240223843/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (781278017/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (40465821/500000000) := imul_nn (781278017/10000000000) (40465821/500000000) hp18 hs18 (by norm_num)
  have hS18 : (197682143/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (36104531/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (27501167/78125000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4036503443/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt144.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-239079249/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1883432463/10000000000) := imul_px (-239079249/1250000000) (-1883432463/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-742803551/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-17882169/250000000) := imul_px (-742803551/10000000000) (-17882169/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1714951849/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1161341843/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (111093833/400000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3321216683/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-937906699/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-908989187/10000000000) := imul_px (-937906699/10000000000) (-908989187/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-881887821/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1733729413/10000000000) := imul_px (-881887821/5000000000) (-1733729413/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-663214637/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-207033103/1000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1013570183/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (158748727/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt150.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt150.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt150.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt150.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (364858401/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (97105597/2500000000) := imul_nn (364858401/10000000000) (97105597/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-76080677/400000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-234465333/1250000000) := imul_px (-76080677/400000000) (-234465333/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-2288000147/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-840954321/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-444223371/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-144117697/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt153.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt153.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt153.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt153.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (87071533/625000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (22237557/156250000) := imul_nn (87071533/625000000) (22237557/156250000) hp22 hc22 (by norm_num)
  have hi22 : (-314445693/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-613994127/5000000000) := imul_px (-314445693/2500000000) (-613994127/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-894855619/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-129352497/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1073114757/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-47381989/312500000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt156.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (362402029/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (918180871/5000000000) := imul_nn (362402029/2000000000) (918180871/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-97966169/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-174137581/10000000000) := imul_px (-97966169/5000000000) (-174137581/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (458577263/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (394414187/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-585540463/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1690361229/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt159.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt159.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt159.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt159.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1562708711/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (795717101/5000000000) := imul_nn (1562708711/10000000000) (795717101/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (418442677/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (432186069/5000000000) := imul_nn (418442677/5000000000) (432186069/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (2479863237/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (63381819/200000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-752638249/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-825989091/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (23062038206739564019/512000000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (69499/65536) (70213/65536) hx25r (by norm_num)
  have hd25 := dtrig _ (2183/2048) (357/65536) (by norm_num) hx25
  have hc25r : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442343571/5000000000) := cos_encl2 _ (2183/2048) (isub (1197315167/2500000000) (2442343571/5000000000) (imul_nn (4836938021/10000000000) (4837009789/10000000000) pt162.1 hd25.1 (by norm_num)) (imul_px (-47677353/10000000000) (47677353/10000000000) pt162.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8778682261/10000000000) := sin_encl2 _ (2183/2048) (iadd (1745170853/2000000000) (8778682261/10000000000) (imul_nn (8752203333/10000000000) (8752333193/10000000000) pt162.2 hd25.1 (by norm_num)) (imul_px (-6587267/2500000000) (6587267/2500000000) pt162.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2442343571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8778682261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (52132727/625000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (861509481/10000000000) := imul_nn (52132727/625000000) (861509481/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1519742139/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (61931647/400000000) := imul_nn (1519742139/10000000000) (61931647/400000000) hp25 hs25 (by norm_num)
  have hS25 : (3313986869/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4030600431/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (14465641/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (180575521/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (186744319269723119229/4096000000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687333/1048576) (1699035/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3307/2048) (5851/1048576) (by norm_num) hx26
  have hc26r : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47950469/1250000000) := cos_encl2 _ (3307/2048) (isub (-495101799/10000000000) (-47950469/1250000000) (imul_py (-109839049/2500000000) (-87869871/2000000000) pt165.1 hd26.1 (by norm_num)) (imul_px (-55745603/10000000000) (55745603/10000000000) pt165.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (999279523/1000000000) := sin_encl2 _ (3307/2048) (iadd (998773653/1000000000) (999279523/1000000000) (imul_nn (1998037623/2000000000) (1998068729/2000000000) pt165.2 hd26.1 (by norm_num)) (imul_nx (-490317/2000000000) (490317/2000000000) pt165.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47950469/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (999279523/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-42747021/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-65402763/10000000000) := imul_px (-42747021/5000000000) (-65402763/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (68114617/400000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (862776553/5000000000) := imul_nn (68114617/400000000) (862776553/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3228492827/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (991299417/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (858665533/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (244785519/1000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp169 rp170 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (23613435206089495091/512000000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241401/1048576) (2252935/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4389/2048) (5767/1048576) (by norm_num) hx27
  have hc27r : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-536910077/1000000000) := cos_encl2 _ (4389/2048) (isub (-5461654101/10000000000) (-536910077/1000000000) (imul_py (-1353854597/2500000000) (-5415336483/10000000000) pt168.1 hd27.1 (by norm_num)) (imul_px (-46235713/10000000000) (46235713/10000000000) pt168.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1054565241/1250000000) := sin_encl2 _ (4389/2048) (iadd (4188413457/5000000000) (1054565241/1250000000) (imul_nn (262706589/312500000) (4203368997/5000000000) pt168.2 hd27.1 (by norm_num)) (imul_nx (-14891967/5000000000) (14891967/5000000000) pt168.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-536910077/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1054565241/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-924123611/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-44842039/500000000) := imul_px (-924123611/10000000000) (-44842039/500000000) hp27 hc27 (by norm_num)
  have hi27 : (1399243617/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (35686941/250000000) := imul_nn (1399243617/10000000000) (35686941/250000000) hp27 hs27 (by norm_num)
  have hS27 : (36005769/156250000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (383544611/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3116574683/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (387533283/1000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp172 rp173 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47759237667662782593/1024000000000000000) := imul_nn (95495982954828972893/2048000000000000000) (47759237667662782593/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (21677/8192) (21771/8192) hx28r (by norm_num)
  have hd28 := dtrig _ (5431/2048) (47/8192) (by norm_num) hx28
  have hc28r : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8797431983/10000000000) := cos_encl2 _ (5431/2048) (isub (-4425776547/5000000000) (-8797431983/10000000000) (imul_py (-4412282579/5000000000) (-8824419919/10000000000) pt171.1 hd28.1 (by norm_num)) (imul_px (-843373/312500000) (843373/312500000) pt171.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (950913807/2000000000) := sin_encl2 _ (5431/2048) (iadd (2326616587/5000000000) (950913807/2000000000) (imul_nn (2351931197/5000000000) (940787963/2000000000) pt171.2 hd28.1 (by norm_num)) (imul_nx (-2531461/500000000) (2531461/500000000) pt171.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8797431983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (950913807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-734313059/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-180095959/1250000000) := imul_px (-734313059/5000000000) (-180095959/1250000000) hp28 hc28 (by norm_num)
  have hi28 : (762066469/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (788865433/10000000000) := imul_nn (762066469/10000000000) (788865433/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (417871549/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (50862163/312500000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (7575471/19531250) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4664198263/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (673943/4194304) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (1365735/8388608) := rpow_mid 29 (by norm_num) rp175 rp176 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3088780057297459239/65536000000000000) := imul_nn (24125411885910063547/512000000000000000) (3088780057297459239/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1644889/524288) (1650855/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6437/2048) (2983/524288) (by norm_num) hx29
  have hc29r : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999974343/1000000000) := cos_encl2 _ (6437/2048) (isub (-312502281/312500000) (-999974343/1000000000) (imul_py (-9999989141/10000000000) (-9999827281/10000000000) pt174.1 hd29.1 (by norm_num)) (imul_nx (-83851/10000000000) (83851/10000000000) pt174.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (21079433/5000000000) := sin_encl2 _ (6437/2048) (iadd (-7163367/1000000000) (21079433/5000000000) (imul_py (-7368761/5000000000) (-7368641/5000000000) pt174.2 hd29.1 (by norm_num)) (imul_nx (-14224037/2500000000) (14224037/2500000000) pt174.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-999974343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (21079433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-13024759/80000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-803382049/5000000000) := imul_px (-13024759/80000000) (-803382049/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-2915639/2500000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (3431907/5000000000) := imul_px (-2915639/2500000000) (3431907/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-792351777/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (10412559/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (966744649/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4671062077/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2646603/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2682005/16777216) := rpow_mid 30 (by norm_num) rp178 rp179 h1 h2
  have hx30r : (194946430324675516253/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389984692978867778677/8192000000000000000) := imul_nn (194946430324675516253/4096000000000000000) (389984692978867778677/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3787499/1048576) (3799317/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7409/2048) (5909/1048576) (by norm_num) hx30
  have hc30r : (-356551797/400000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4431000417/5000000000) := cos_encl2 _ (7409/2048) (isub (-356551797/400000000) (-4431000417/5000000000) (imul_py (-4443984221/5000000000) (-8887827317/10000000000) pt177.1 hd30.1 (by norm_num)) (imul_nx (-25826483/10000000000) (25826483/10000000000) pt177.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-463309999/1000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-906571033/2000000000) := sin_encl2 _ (7409/2048) (iadd (-463309999/1000000000) (-906571033/2000000000) (imul_py (-4583013963/10000000000) (-572867649/1250000000) pt177.2 hd30.1 (by norm_num)) (imul_nx (-50086027/10000000000) (50086027/10000000000) pt177.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-356551797/400000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4431000417/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-463309999/1000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-906571033/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1424958859/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1397979139/10000000000) := imul_px (-1424958859/10000000000) (-1397979139/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-370323579/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-715057139/10000000000) := imul_px (-370323579/5000000000) (-715057139/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-554327659/2500000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1377154021/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1563165719/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (1978002469/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (649975/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2635015/16777216) := rpow_mid 31 (by norm_num) rp181 rp182 h1 h2
  have hx31r : (196825844599420834083/4096000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12304512714174210929/256000000000000000) := imul_nn (196825844599420834083/4096000000000000000) (12304512714174210929/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4268629/1048576) (4280747/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (8349/2048) (6059/1048576) (by norm_num) hx31
  have hc31r : (-1496033923/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5891047431/10000000000) := cos_encl2 _ (8349/2048) (isub (-1496033923/2500000000) (-5891047431/10000000000) (imul_py (-47501129/80000000) (-2968770999/5000000000) pt180.1 hd31.1 (by norm_num)) (imul_nx (-46494567/10000000000) (46494567/10000000000) pt180.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-1616140231/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8011947727/10000000000) := sin_encl2 _ (8349/2048) (iadd (-1616140231/2000000000) (-8011947727/10000000000) (imul_py (-8046391607/10000000000) (-321850291/400000000) pt180.2 hd31.1 (by norm_num)) (imul_nx (-8577387/2500000000) (8577387/2500000000) pt180.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1496033923/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5891047431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-1616140231/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8011947727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-234965791/2500000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-912912739/10000000000) := imul_px (-234965791/2500000000) (-912912739/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-634573959/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-62079021/500000000) := imul_px (-634573959/5000000000) (-62079021/500000000) hp31 hs31 (by norm_num)
  have hS31 : (-15785869/50000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-57251669/250000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (11607397/62500000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (1357212259/5000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (1277733/8388608) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1295151/8388608) := rpow_mid 32 (by norm_num) rp184 rp185 h1 h2
  have hx32r : (198645584740717615943/4096000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (397384744351022921769/8192000000000000000) := imul_nn (198645584740717615943/4096000000000000000) (397384744351022921769/8192000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4734483/1048576) (4746733/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (9259/2048) (6125/1048576) (by norm_num) hx32
  have hc32r : (-244951409/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922443457/5000000000) := cos_encl2 _ (9259/2048) (isub (-244951409/1250000000) (-922443457/5000000000) (imul_py (-47556633/250000000) (-951116433/5000000000) pt183.1 hd32.1 (by norm_num)) (imul_nx (-1792061/312500000) (1792061/312500000) pt183.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4914256927/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-980612313/1000000000) := sin_encl2 _ (9259/2048) (iadd (-4914256927/5000000000) (-980612313/1000000000) (imul_py (-2454350559/2500000000) (-2454308687/2500000000) pt183.2 hd32.1 (by norm_num)) (imul_nx (-5555809/5000000000) (5555809/5000000000) pt183.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-244951409/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-922443457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4914256927/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-980612313/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-302552283/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-140504413/5000000000) := imul_px (-302552283/10000000000) (-140504413/5000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1517463869/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1493645563/10000000000) := imul_px (-1517463869/10000000000) (-1493645563/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-3459726083/10000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-1285537793/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (339719651/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (244155791/2000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (628281/4194304) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2547689/16777216) := rpow_mid 33 (by norm_num) rp187 rp188 h1 h2
  have hx33r : (50102330975129974411/1024000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (400913053505411602163/8192000000000000000) := imul_nn (50102330975129974411/1024000000000000000) (400913053505411602163/8192000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (324125/65536) (324899/65536) hx33r (by norm_num)
  have hd33 := dtrig _ (10141/2048) (387/65536) (by norm_num) hx33
  have hc33r : (2312535773/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2427315481/10000000000) := cos_encl2 _ (10141/2048) (isub (2312535773/10000000000) (2427315481/10000000000) (imul_nn (1184952483/5000000000) (148121643/625000000) pt186.1 hd33.1 (by norm_num)) (imul_nx (-57369193/10000000000) (57369193/10000000000) pt186.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-1945820899/2000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9700945323/10000000000) := sin_encl2 _ (10141/2048) (iadd (-1945820899/2000000000) (-9700945323/10000000000) (imul_py (-9715109603/10000000000) (-1942988043/2000000000) pt186.2 hd33.1 (by norm_num)) (imul_px (-3498723/2500000000) (3498723/2500000000) pt186.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (2312535773/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (2427315481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-1945820899/2000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9700945323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (346403667/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (368597803/10000000000) := imul_nn (346403667/10000000000) (368597803/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-738702193/5000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1453142077/10000000000) := imul_px (-738702193/5000000000) (-1453142077/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-194582651/625000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-2202477783/10000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-227536947/2000000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (-116181561/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (618179/4194304) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (1253509/8388608) := rpow_mid 34 (by norm_num) rp190 rp191 h1 h2
  have hx34r : (202120406189370163521/4096000000000000000) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (80867204822623457993/1638400000000000000) := imul_nn (202120406189370163521/4096000000000000000) (80867204822623457993/1638400000000000000) hT hL34 (by norm_num)
  have hx34 := ared 7 (351479/65536) (352265/65536) hx34r (by norm_num)
  have hd34 := dtrig _ (2749/512) (393/65536) (by norm_num) hx34
  have hc34r : (1211574401/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3076483571/5000000000) := cos_encl2 _ (2749/512) (isub (1211574401/2000000000) (3076483571/5000000000) (imul_nn (1526341171/2500000000) (6105474463/10000000000) pt189.1 hd34.1 (by norm_num)) (imul_nx (-47492679/10000000000) (47492679/10000000000) pt189.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34r : (-397820477/500000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7883041691/10000000000) := sin_encl2 _ (2749/512) (iadd (-397820477/500000000) (-7883041691/10000000000) (imul_py (-494987301/625000000) (-1583930883/2000000000) pt189.2 hd34.1 (by norm_num)) (imul_px (-9153181/2500000000) (9153181/2500000000) pt189.1 hd34.2 (by norm_num)) (by norm_num))
  have hc34 : (1211574401/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (3076483571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc34r; exact hc34r
  have hs34 : (-397820477/500000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7883041691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs34r; exact hs34r
  have hr34 : (892841639/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (229859343/2500000000) := imul_nn (892841639/10000000000) (229859343/2500000000) hp34 hc34 (by norm_num)
  have hi34 : (-59446281/500000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-18153827/156250000) := imul_px (-59446281/500000000) (-18153827/156250000) hp34 hs34 (by norm_num)
  have hS34 : (-2220480777/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-1283040411/10000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (-465322071/2000000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (-27884161/200000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1217051/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (617037/4194304) := rpow_mid 35 (by norm_num) rp193 rp194 h1 h2
  have hx35r : (40756376968066869681/819200000000000000) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (203829882039270676099/4096000000000000000) := imul_nn (40756376968066869681/819200000000000000) (203829882039270676099/4096000000000000000) hT hL35 (by norm_num)
  have hx35 := ared 7 (6049169/1048576) (6061679/1048576) hx35r (by norm_num)
  have hd35 := dtrig _ (11827/2048) (6255/1048576) (by norm_num) hx35
  have hc35r : (1741325497/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4382422933/5000000000) := cos_encl2 _ (11827/2048) (isub (1741325497/2000000000) (4382422933/5000000000) (imul_nn (8735658961/10000000000) (873581439/1000000000) pt192.1 hd35.1 (by norm_num)) (imul_nx (-7257869/2500000000) (7257869/2500000000) pt192.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35r : (-983778221/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240729109/500000000) := sin_encl2 _ (11827/2048) (iadd (-983778221/2000000000) (-240729109/500000000) (imul_py (-2433389969/5000000000) (-4866693347/10000000000) pt192.2 hd35.1 (by norm_num)) (imul_px (-52111167/10000000000) (52111167/10000000000) pt192.1 hd35.2 (by norm_num)) (by norm_num))
  have hc35 : (1741325497/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (4382422933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc35r; exact hc35r
  have hs35 : (-983778221/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-240729109/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs35r; exact hs35r
  have hr35 : (126319047/1000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (644711757/5000000000) := imul_nn (126319047/1000000000) (644711757/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-144726649/2000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-349258903/5000000000) := imul_px (-144726649/2000000000) (-349258903/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-957290307/10000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (6383103/10000000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (-7625609/25000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (-65397683/312500000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2397153/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (1215475/8388608) := rpow_mid 36 (by norm_num) rp196 rp197 h1 h2
  have hx36r : (205396554995434463037/4096000000000000000) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (82177973000483959383/1638400000000000000) := imul_nn (205396554995434463037/4096000000000000000) (82177973000483959383/1638400000000000000) hT hL36 (by norm_num)
  have hx36 := ared 7 (6462731/1048576) (6475509/1048576) hx36r (by norm_num)
  have hd36 := dtrig _ (12635/2048) (6389/1048576) (by norm_num) hx36
  have hc36r : (496413603/500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988457691/2000000000) := cos_encl2 _ (12635/2048) (isub (496413603/500000000) (1988457691/2000000000) (imul_nn (2483797011/2500000000) (9935372471/10000000000) pt195.1 hd36.1 (by norm_num)) (imul_nx (-432249/625000000) (432249/625000000) pt195.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36r : (-239120411/2000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-537254017/5000000000) := sin_encl2 _ (12635/2048) (iadd (-239120411/2000000000) (-537254017/5000000000) (imul_py (-56753279/500000000) (-1135044509/10000000000) pt195.2 hd36.1 (by norm_num)) (imul_px (-2421459/400000000) (2421459/400000000) pt195.1 hd36.2 (by norm_num)) (by norm_num))
  have hc36 : (496413603/500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (1988457691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc36r; exact hc36r
  have hs36 : (-239120411/2000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-537254017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs36r; exact hs36r
  have hr36 : (709282969/5000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (720298473/5000000000) := imul_nn (709282969/5000000000) (720298473/5000000000) hp36 hc36 (by norm_num)
  have hi36 : (-3464757/200000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-153527269/10000000000) := imul_px (-3464757/200000000) (-153527269/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (461275631/10000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (1446980049/10000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (-64469629/200000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (-718801/3200000) := SI_step 35 hI35 hi36 (by norm_num)
  have e1 := imul_py (-666967367/10000000000) (-105408689/5000000000) hM hS36 (by norm_num)
  have e2 := imul_px (-45118116033/10000000000) (-6286547381/2000000000) hT hI36 (by norm_num)
  have e3 := icmul (6383546721/1250000000) (6482686257/1250000000) (((36:ℕ)):ℝ) (by positivity) hr36 (by norm_num)
  have hPR : (20637853/39062500) ≤ PRe 36 σ t ∧ PRe 36 σ t ≤ (20217935773/10000000000) := iadd (20637853/39062500) (20217935773/10000000000) (iadd (-228925417/50000000) (-31643554283/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3227409099/5000000000) (20252951587/10000000000) hT hS36 (by norm_num)
  have f2 := imul_nx (1026607873/10000000000) (1485823481/10000000000) hM hI36 (by norm_num)
  have f3 := icmul (-31182813/50000000) (-1381745421/2500000000) (((36:ℕ)):ℝ) (by positivity) hi36 (by norm_num)
  have hPI : (10495976401/10000000000) ≤ PIm 36 σ t ∧ PIm 36 σ t ≤ (12731453157/5000000000) := isub (10495976401/10000000000) (12731453157/5000000000) (isub (4968994717/10000000000) (9613171857/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-132805031/2000000000) (-648328963/10000000000) hM hr36 (by norm_num)
  have u2 := imul_px (-1212379463/5000000000) (-429673949/2000000000) hT hi36 (by norm_num)
  have hY := iadd (-3088784081/10000000000) (-699174677/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19850572233/10000000000) (20163609183/10000000000) hT hr36 (by norm_num)
  have v2 := imul_nx (70166759/10000000000) (39925911/5000000000) hM hi36 (by norm_num)
  have hYI := isub (19770720411/10000000000) (2511680303/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-39231600073/200000000) (-980309207737/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5466175079/5000000000) (3007104397/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-14129230813/500000000) (-3476583127/125000000) hw hr36 (by norm_num)
  have g2 := imul_px (-208377721/10000000000) (-83920693/5000000000) hwi hi36 (by norm_num)
  have hZ := iadd (-282792993981/10000000000) (-139147245773/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (310165191/2000000000) (346562033/2000000000) hwi hr36 (by norm_num)
  have g4 := imul_nx (30100839087/10000000000) (8495497561/2500000000) hw hi36 (by norm_num)
  have hZI := isub (-32431164289/10000000000) (-14184014461/5000000000) g3 g4 (by norm_num)
  have hPR2 : (602702631/1000000000) ≤ PRe2 36 σ t ∧ PRe2 36 σ t ≤ (21118127603/10000000000) := PRe2_encl 36 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (374183049/10000000000) ≤ PIm2 36 σ t ∧ PIm2 36 σ t ≤ (969492461/625000000) := PIm2_encl 36 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (602702631/1000000000)^2 ≤ PRe2 36 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (374183049/10000000000)^2 ≤ PIm2 36 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 36 σ t (69/128) (139/256) (114661/8192) (1215475/8388608) (602702631/1000000000) (374183049/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp36.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (229349/16384)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (229349/16384) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (79486306357223358533/8192000000000000000) := imul_nn (39738474435038552127/4096000000000000000) (79486306357223358533/8192000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (896049/262144) (896463/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3501/1024) (207/262144) (by norm_num) hx2
  have hc2r : (-4809999449/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192313433/200000000) := cos_encl2 _ (3501/1024) (isub (-4809999449/5000000000) (-192313433/200000000) (imul_py (-4808918387/5000000000) (-4808916887/5000000000) pt198.1 hd2.1 (by norm_num)) (imul_nx (-540531/2500000000) (540531/2500000000) pt198.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-686424767/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2730508909/10000000000) := sin_encl2 _ (3501/1024) (iadd (-686424767/2500000000) (-2730508909/10000000000) (imul_py (-85565763/312500000) (-2738103561/10000000000) pt198.2 hd2.1 (by norm_num)) (imul_nx (-1898663/2500000000) (1898663/2500000000) pt198.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4809999449/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192313433/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-686424767/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2730508909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-264826301/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3299891589/5000000000) := imul_px (-264826301/400000000) (-3299891589/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-944819921/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-937051899/5000000000) := imul_px (-944819921/5000000000) (-937051899/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (135173699/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1700108411/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-944819921/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-937051899/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (251965629793946251651/16384000000000000000) := imul_nn (62983991815433648329/4096000000000000000) (251965629793946251651/16384000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2949087/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2879/1024) (991/1048576) (by norm_num) hx3
  have hc3r : (-1892652449/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378285271/400000000) := cos_encl2 _ (2879/1024) (isub (-1892652449/2000000000) (-378285271/400000000) (imul_py (-9460199123/10000000000) (-9460194897/10000000000) pt199.1 hd3.1 (by norm_num)) (imul_px (-1531561/5000000000) (1531561/5000000000) pt199.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3232142889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1625012921/5000000000) := sin_encl2 _ (2879/1024) (iadd (3232142889/10000000000) (1625012921/5000000000) (imul_nn (3241083641/10000000000) (324108509/1000000000) pt199.2 hd3.1 (by norm_num)) (imul_nx (-558797/625000000) (558797/625000000) pt199.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1892652449/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-378285271/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3232142889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1625012921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5234109383/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1302079267/2500000000) := imul_px (-5234109383/10000000000) (-1302079267/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (890017469/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1797582093/10000000000) := imul_nn (890017469/5000000000) (1797582093/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-463691727/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-904050123/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-13700613/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-15304341/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15897261271434488611/819200000000000000) := imul_nn (79476948870130421619/4096000000000000000) (15897261271434488611/819200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (72613/131072) (72923/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1137/2048) (155/131072) (by norm_num) hx4
  have hc4r : (2122959723/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126077793/2500000000) := cos_encl2 _ (1137/2048) (isub (2122959723/2500000000) (2126077793/2500000000) (imul_nn (424903603/500000000) (2124519501/2500000000) pt200.1 hd4.1 (by norm_num)) (imul_px (-389573/625000000) (389573/625000000) pt200.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1052174749/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2640488171/5000000000) := sin_encl2 _ (1137/2048) (iadd (1052174749/2000000000) (2640488171/5000000000) (imul_nn (3294327/6250000) (5270926887/10000000000) pt200.2 hd4.1 (by norm_num)) (imul_px (-2009891/2000000000) (2009891/2000000000) pt200.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2122959723/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2126077793/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1052174749/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2640488171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2000192809/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (402801713/1000000000) := imul_nn (2000192809/5000000000) (402801713/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (1239161737/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (500260697/2000000000) := imul_nn (1239161737/5000000000) (500260697/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (214561871/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (554979221/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (236871857/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (121239089/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36912297577905252151/1638400000000000000) := imul_nn (184539760477499361387/8192000000000000000) (36912297577905252151/1638400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3855895/1048576) (3858921/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3767/1024) (1513/1048576) (by norm_num) hx5
  have hc5r : (-8599249941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8584475353/10000000000) := cos_encl2 _ (3767/1024) (isub (-8599249941/10000000000) (-8584475353/10000000000) (imul_py (-107398339/125000000) (-4295929087/5000000000) pt201.1 hd5.1 (by norm_num)) (imul_nx (-7382821/10000000000) (7382821/10000000000) pt201.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-128225479/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2552109631/5000000000) := sin_encl2 _ (3767/1024) (iadd (-128225479/250000000) (-2552109631/5000000000) (imul_py (-1637319/3200000) (-5116616547/10000000000) pt201.2 hd5.1 (by norm_num)) (imul_nx (-2479457/2000000000) (2479457/2000000000) pt201.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8599249941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8584475353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-128225479/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2552109631/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-902842987/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-447821323/1250000000) := imul_px (-902842987/2500000000) (-447821323/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1077000671/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2130150653/10000000000) := imul_px (-1077000671/5000000000) (-2130150653/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-732876619/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-13626537/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (53679307/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (294631127/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (82187648501637861361/3276800000000000000) := imul_nn (205444932501050920981/8192000000000000000) (82187648501637861361/3276800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632845/262144) (1633715/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1595/256) (435/262144) (by norm_num) hx6
  have hc6r : (9985219921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9986982411/10000000000) := cos_encl2 _ (1595/256) (isub (9985219921/10000000000) (9986982411/10000000000) (imul_nn (9986094291/10000000000) (9986108041/10000000000) pt202.1 hd6.1 (by norm_num)) (imul_nx (-87437/1000000000) (87437/1000000000) pt202.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543492319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51034983/1000000000) := sin_encl2 _ (1595/256) (iadd (-543492319/10000000000) (-51034983/1000000000) (imul_py (-263460719/5000000000) (-526920711/10000000000) pt202.2 hd6.1 (by norm_num)) (imul_px (-16570881/10000000000) (16570881/10000000000) pt202.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9985219921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9986982411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543492319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-51034983/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (377438001/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3801563743/10000000000) := imul_nn (377438001/1000000000) (3801563743/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-10344069/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-96455271/5000000000) := imul_px (-10344069/500000000) (-96455271/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (577156693/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2438910043/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (979481/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20344117/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (111573136693972832799/4096000000000000000) := imul_nn (223120003600724150519/8192000000000000000) (111573136693972832799/4096000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (551331/262144) (552285/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4311/2048) (477/262144) (by norm_num) hx7
  have hc7r : (-5107051231/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1015144119/2000000000) := cos_encl2 _ (4311/2048) (isub (-5107051231/10000000000) (-1015144119/2000000000) (imul_py (-318211883/625000000) (-2545690849/5000000000) pt203.1 hd7.1 (by norm_num)) (imul_px (-15661103/10000000000) (15661103/10000000000) pt203.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8597564411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8616107357/10000000000) := sin_encl2 _ (4311/2048) (iadd (8597564411/10000000000) (8616107357/10000000000) (imul_nn (8606828759/10000000000) (8606843009/10000000000) pt203.2 hd7.1 (by norm_num)) (imul_nx (-2316087/2500000000) (2316087/2500000000) pt203.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5107051231/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1015144119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8597564411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8616107357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1788997379/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1764556977/10000000000) := imul_px (-1788997379/10000000000) (-1764556977/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (46701781/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1509108953/5000000000) := imul_nn (46701781/156250000) (1509108953/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (519629393/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (337176533/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (374593729/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3119938491/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (476917838142933056723/16384000000000000000) := imul_nn (238430846610444467561/8192000000000000000) (476917838142933056723/16384000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2082589/524288) (2084579/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8139/2048) (995/524288) (by norm_num) hx8
  have hc8r : (-1348822957/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3358014443/5000000000) := cos_encl2 _ (8139/2048) (isub (-1348822957/2000000000) (-3358014443/5000000000) (imul_py (-841259737/1250000000) (-269202631/400000000) pt204.1 hd8.1 (by norm_num)) (imul_nx (-14036889/10000000000) (14036889/10000000000) pt204.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7409126357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-115368253/156250000) := sin_encl2 _ (8139/2048) (iadd (-7409126357/10000000000) (-115368253/156250000) (imul_py (-1479270787/2000000000) (-3698170307/5000000000) pt204.2 hd8.1 (by norm_num)) (imul_nx (-6386211/5000000000) (6386211/5000000000) pt204.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348822957/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3358014443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7409126357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-115368253/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2198382273/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-434302867/2000000000) := imul_px (-2198382273/10000000000) (-434302867/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-301894551/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1193675939/5000000000) := imul_px (-301894551/1250000000) (-1193675939/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-20984411/125000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1497161269/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (36349589/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (732586613/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (503931259587689070739/16384000000000000000) := imul_nn (62983991815460249681/2048000000000000000) (503931259587689070739/16384000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5898173/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2879/512) (1981/1048576) (by norm_num) hx9
  have hc9r : (246483567/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (494416171/625000000) := cos_encl2 _ (2879/512) (isub (246483567/312500000) (494416171/625000000) (imul_nn (7899059391/10000000000) (7899073489/10000000000) pt205.1 hd9.1 (by norm_num)) (imul_nx (-11585247/10000000000) (11585247/10000000000) pt205.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6147185223/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3058663981/5000000000) := sin_encl2 _ (2879/512) (iadd (-6147185223/10000000000) (-3058663981/5000000000) (imul_py (-1226452413/2000000000) (-76653139/125000000) pt205.2 hd9.1 (by norm_num)) (imul_px (-7461579/5000000000) (7461579/5000000000) pt205.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (246483567/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (494416171/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6147185223/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3058663981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (478458073/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1210003299/5000000000) := imul_nn (478458073/2000000000) (1210003299/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1880529713/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1855400661/10000000000) := imul_px (-1880529713/10000000000) (-1855400661/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (142707497/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (922845329/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1298936289/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-35087939/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (264047794246648017681/8192000000000000000) := imul_nn (26401670934768298571/819200000000000000) (264047794246648017681/8192000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (425947/524288) (428069/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (417/512) (1061/524288) (by norm_num) hx10
  have hc10r : (6847929237/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6877382027/10000000000) := cos_encl2 _ (417/512) (isub (6847929237/10000000000) (6877382027/10000000000) (imul_nn (1372529721/2000000000) (6862662659/10000000000) pt206.1 hd10.1 (by norm_num)) (imul_px (-1839921/1250000000) (1839921/1250000000) pt206.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7259601211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3643696003/5000000000) := sin_encl2 _ (417/512) (iadd (7259601211/10000000000) (3643696003/5000000000) (imul_nn (7273489161/10000000000) (909188007/1250000000) pt206.2 hd10.1 (by norm_num)) (imul_px (-277759/200000000) (277759/200000000) pt206.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6847929237/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6877382027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7259601211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3643696003/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (392301823/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1987746059/10000000000) := imul_nn (392301823/2000000000) (1987746059/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (207942773/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (263281229/1250000000) := imul_nn (207942773/1000000000) (263281229/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (13375233/50000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (727647847/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (780491441/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (122929473/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (549954882921238169787/16384000000000000000) := imul_nn (137472534937113289937/4096000000000000000) (549954882921238169787/16384000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2250467/1048576) (2255133/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (275/128) (2333/1048576) (by norm_num) hx11
  have hc11r : (-1369783197/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1088368113/2000000000) := cos_encl2 _ (275/128) (isub (-1369783197/2500000000) (-1088368113/2000000000) (imul_py (-1092098687/2000000000) (-2730239959/5000000000) pt207.1 hd11.1 (by norm_num)) (imul_px (-18639353/10000000000) (18639353/10000000000) pt207.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4182680121/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (335587173/400000000) := sin_encl2 _ (275/128) (iadd (4182680121/5000000000) (335587173/400000000) (imul_nn (1675501883/2000000000) (1047191269/1250000000) pt207.2 hd11.1 (by norm_num)) (imul_nx (-12149173/10000000000) (12149173/10000000000) pt207.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1369783197/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1088368113/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4182680121/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (335587173/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1504306471/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-59205477/400000000) := imul_px (-1504306471/10000000000) (-59205477/400000000) hp11 hc11 (by norm_num)
  have hi11 : (568827699/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (460680527/2000000000) := imul_nn (568827699/2500000000) (460680527/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1170740129/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1430454463/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3055802237/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3286838419/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (569910855222432820657/16384000000000000000) := imul_nn (284921881371234430643/8192000000000000000) (569910855222432820657/16384000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1764005/524288) (1766235/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6895/2048) (1115/524288) (by norm_num) hx12
  have hc12r : (-9752450261/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871467109/5000000000) := cos_encl2 _ (6895/2048) (isub (-9752450261/10000000000) (-4871467109/5000000000) (imul_py (-4873851631/5000000000) (-9747681217/10000000000) pt208.1 hd12.1 (by norm_num)) (imul_nx (-4746999/10000000000) (4746999/10000000000) pt208.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-112641639/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2211366971/10000000000) := sin_encl2 _ (6895/2048) (iadd (-112641639/500000000) (-2211366971/10000000000) (imul_py (-174383/781250) (-2232097351/10000000000) pt208.2 hd12.1 (by norm_num)) (imul_nx (-1036519/500000000) (1036519/500000000) pt208.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9752450261/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4871467109/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-112641639/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2211366971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2554864349/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-315964161/1250000000) := imul_px (-2554864349/10000000000) (-315964161/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (-295089029/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-573718507/10000000000) := imul_px (-295089029/5000000000) (-573718507/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-69206211/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-43890353/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2465624179/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (339139989/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58826857018465085807/1638400000000000000) := imul_nn (294099658275789741939/8192000000000000000) (58826857018465085807/1638400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4702327/1048576) (4707209/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9189/2048) (2441/1048576) (by norm_num) hx13
  have hc13r : (-451866823/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2213949173/10000000000) := cos_encl2 _ (9189/2048) (isub (-451866823/2000000000) (-2213949173/10000000000) (imul_py (-89465787/400000000) (-2236638613/10000000000) pt209.1 hd13.1 (by norm_num)) (imul_nx (-141809/62500000) (141809/62500000) pt209.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-609491797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1948285777/2000000000) := sin_encl2 _ (9189/2048) (iadd (-609491797/625000000) (-1948285777/2000000000) (imul_py (-1218332753/1250000000) (-9746635613/10000000000) pt209.2 hd13.1 (by norm_num)) (imul_nx (-650841/1250000000) (650841/1250000000) pt209.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-451866823/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2213949173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-609491797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1948285777/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-566885851/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-274979913/5000000000) := imul_px (-566885851/10000000000) (-274979913/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-122341277/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1209918141/5000000000) := imul_px (-122341277/500000000) (-1209918141/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1951010071/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1647218651/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18798639/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (29328363/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (75658144936266855631/2048000000000000000) := imul_nn (3782461905886344319/102400000000000000) (75658144936266855631/2048000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790419/1048576) (5795117/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5657/1024) (2349/1048576) (by norm_num) hx14
  have hc14r : (7241388459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7272232917/10000000000) := cos_encl2 _ (5657/1024) (isub (7241388459/10000000000) (7272232917/10000000000) (imul_nn (7256801583/10000000000) (7256819793/10000000000) pt210.1 hd14.1 (by norm_num)) (imul_nx (-3853281/2500000000) (3853281/2500000000) pt210.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3448279691/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858003617/1250000000) := sin_encl2 _ (5657/1024) (iadd (-3448279691/5000000000) (-858003617/1250000000) (imul_py (-860037849/1250000000) (-3440142763/5000000000) pt210.2 hd14.1 (by norm_num)) (imul_px (-1625659/1000000000) (1625659/1000000000) pt210.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7241388459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7272232917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3448279691/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-858003617/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (863932661/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (109575501/625000000) := imul_nn (863932661/5000000000) (109575501/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-332527941/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-163782369/1000000000) := imul_px (-332527941/2000000000) (-163782369/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-223144749/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (21197873/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-821920533/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-67227003/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2426127365518733591/64000000000000000) := imul_nn (310507744108472834131/8192000000000000000) (2426127365518733591/64000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (107301/524288) (109787/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (53/256) (1243/524288) (by norm_num) hx15
  have hc15r : (9781553807/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9791328073/10000000000) := cos_encl2 _ (53/256) (isub (9781553807/10000000000) (9791328073/10000000000) (imul_nn (9786427187/10000000000) (9786454693/10000000000) pt211.1 hd15.1 (by norm_num)) (imul_px (-243669/500000000) (243669/500000000) pt211.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1016173361/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039378313/5000000000) := sin_encl2 _ (53/256) (iadd (1016173361/5000000000) (1039378313/5000000000) (imul_nn (411109757/2000000000) (2055554563/10000000000) pt211.2 hd15.1 (by norm_num)) (imul_px (-23202063/10000000000) (23202063/10000000000) pt211.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9781553807/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9791328073/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1016173361/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1039378313/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1124078869/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2274339179/10000000000) := imul_nn (1124078869/5000000000) (2274339179/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (58388423/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (96571121/2000000000) := imul_nn (58388423/1250000000) (96571121/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2025012989/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (74385267/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-588366841/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-172336891/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (158972612714294199981/4096000000000000000) := imul_nn (158953897740313931281/4096000000000000000) (158972612714294199981/4096000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1166767/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1137/1024) (2479/1048576) (by norm_num) hx16
  have hc16r : (44222741/100000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (892929077/2000000000) := cos_encl2 _ (1137/1024) (isub (44222741/100000000) (892929077/2000000000) (imul_nn (4443453533/10000000000) (138858311/312500000) pt212.1 hd16.1 (by norm_num)) (imul_px (-21179433/10000000000) (21179433/10000000000) pt212.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019471/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484527313/5000000000) := sin_encl2 _ (1137/1024) (iadd (8948019471/10000000000) (4484527313/5000000000) (imul_nn (895852453/1000000000) (8958549567/10000000000) pt212.2 hd16.1 (by norm_num)) (imul_px (-10505059/10000000000) (10505059/10000000000) pt212.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (44222741/100000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (892929077/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019471/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4484527313/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (490699781/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (500796527/5000000000) := imul_nn (490699781/5000000000) (500796527/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (496440417/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2012106683/10000000000) := imul_nn (496440417/2500000000) (2012106683/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3006412551/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1690960799/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (404513993/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (287605557/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (649794647246154350739/16384000000000000000) := imul_nn (81214768810680500359/2048000000000000000) (649794647246154350739/16384000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2056715/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1003/512) (2571/1048576) (by norm_num) hx17
  have hc17r : (-3807813681/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1881206483/5000000000) := cos_encl2 _ (1003/512) (isub (-3807813681/10000000000) (-1881206483/5000000000) (imul_py (-3785119013/10000000000) (-1892553817/5000000000) pt213.1 hd17.1 (by norm_num)) (imul_px (-5673667/2500000000) (5673667/2500000000) pt213.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4623327849/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2316311241/2500000000) := sin_encl2 _ (1003/512) (iadd (4623327849/5000000000) (2316311241/2500000000) (imul_nn (9255936419/10000000000) (9255964243/10000000000) pt213.2 hd17.1 (by norm_num)) (imul_nx (-9280721/10000000000) (9280721/10000000000) pt213.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3807813681/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1881206483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4623327849/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2316311241/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-826774491/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-201981139/2500000000) := imul_px (-826774491/10000000000) (-201981139/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (248198439/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2011723479/10000000000) := imul_nn (248198439/1250000000) (2011723479/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (108981903/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1286998521/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1397307749/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3162145707/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (33145193615096640697/819200000000000000) := imul_nn (41426614516503034883/1024000000000000000) (33145193615096640697/819200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890127/1048576) (2895473/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2825/1024) (2673/1048576) (by norm_num) hx18
  have hc18r : (-290179141/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9266658907/10000000000) := cos_encl2 _ (2825/1024) (isub (-290179141/312500000) (-9266658907/10000000000) (imul_py (-463810539/500000000) (-9276180639/10000000000) pt214.1 hd18.1 (by norm_num)) (imul_px (-2380433/2500000000) (2380433/2500000000) pt214.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (927891813/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879436347/5000000000) := sin_encl2 _ (2825/1024) (iadd (927891813/2500000000) (1879436347/5000000000) (imul_nn (233450869/625000000) (1867613021/5000000000) pt214.2 hd18.1 (by norm_num)) (imul_nx (-5911663/2500000000) (5911663/2500000000) pt214.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-290179141/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9266658907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (927891813/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1879436347/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-97749853/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1929075151/10000000000) := imul_px (-97749853/500000000) (-1929075151/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1207267/15625000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (791384531/10000000000) := imul_nn (1207267/15625000) (791384531/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (224641/10000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (644921891/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1783633189/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1976765119/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (84413016929131168033/2048000000000000000) := imul_nn (337612317790095280839/8192000000000000000) (84413016929131168033/2048000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683711/1048576) (3689089/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (225/64) (2689/1048576) (by norm_num) hx19
  have hc19r : (-9317985821/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9299215793/10000000000) := cos_encl2 _ (225/64) (isub (-9317985821/10000000000) (-9299215793/10000000000) (imul_py (-581788507/625000000) (-4654292751/5000000000) pt215.1 hd19.1 (by norm_num)) (imul_nx (-9369709/10000000000) (9369709/10000000000) pt215.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-735518157/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226864761/625000000) := sin_encl2 _ (225/64) (iadd (-735518157/2000000000) (-226864761/625000000) (imul_py (-57089367/156250000) (-3653707473/10000000000) pt215.2 hd19.1 (by norm_num)) (imul_nx (-23871297/10000000000) (23871297/10000000000) pt215.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317985821/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9299215793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-735518157/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-226864761/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-476358883/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1879847993/10000000000) := imul_px (-476358883/2500000000) (-1879847993/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-752030781/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-18344397/250000000) := imul_px (-752030781/10000000000) (-18344397/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-420198633/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-617463051/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2815235597/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1609877179/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (687068201207539778563/16384000000000000000) := imul_nn (343493658217866151389/8192000000000000000) (687068201207539778563/16384000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4442305/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8671/2048) (2753/1048576) (by norm_num) hx20
  have hc20r : (-925561519/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-458117997/1000000000) := cos_encl2 _ (8671/2048) (isub (-925561519/2000000000) (-458117997/1000000000) (imul_py (-2302250859/5000000000) (-4604485847/10000000000) pt216.1 hd20.1 (by norm_num)) (imul_nx (-23305877/10000000000) (23305877/10000000000) pt216.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8888944481/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1772947193/2000000000) := sin_encl2 _ (8671/2048) (iadd (-8888944481/10000000000) (-1772947193/2000000000) (imul_py (-8876855521/10000000000) (-355072997/400000000) pt216.2 hd20.1 (by norm_num)) (imul_nx (-18889/15625000) (18889/15625000) pt216.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-925561519/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-458117997/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8888944481/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1772947193/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-920532647/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-180130977/2000000000) := imul_px (-920532647/10000000000) (-180130977/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1768129599/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-435699307/2500000000) := imul_px (-1768129599/10000000000) (-435699307/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2601327179/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2135580987/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (523552999/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (147695713/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4364113603560219173/102400000000000000) := imul_nn (349087987231697393941/8192000000000000000) (4364113603560219173/102400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1288127/262144) (1289537/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10069/2048) (705/262144) (by norm_num) hx21
  have hc21r : (200066273/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026670357/5000000000) := cos_encl2 _ (10069/2048) (isub (200066273/1000000000) (1026670357/5000000000) (imul_nn (253374757/1250000000) (506751347/2500000000) pt217.1 hd21.1 (by norm_num)) (imul_nx (-13167663/5000000000) (13167663/5000000000) pt217.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4898929541/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893460483/5000000000) := sin_encl2 _ (10069/2048) (iadd (-4898929541/5000000000) (-4893460483/5000000000) (imul_py (-9792407731/10000000000) (-9792372317/10000000000) pt217.2 hd21.1 (by norm_num)) (imul_px (-5451351/10000000000) (5451351/10000000000) pt217.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (200066273/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1026670357/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4898929541/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4893460483/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (76609001/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (49729321/1250000000) := imul_nn (76609001/2000000000) (49729321/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-1898334263/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-374758937/2000000000) := imul_px (-1898334263/10000000000) (-374758937/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1109141087/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1737746419/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-170245653/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-79367511/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (708927495635482142337/16384000000000000000) := imul_nn (354422018744409745553/8192000000000000000) (708927495635482142337/16384000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917815/524288) (2920521/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11403/2048) (1353/524288) (by norm_num) hx22
  have hc22r : (3765960799/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891449317/2500000000) := cos_encl2 _ (11403/2048) (isub (3765960799/5000000000) (1891449317/2500000000) (imul_nn (471802929/625000000) (3774436001/5000000000) pt218.1 hd22.1 (by norm_num)) (imul_nx (-8462633/5000000000) (8462633/5000000000) pt218.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-657802739/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1307808733/2000000000) := sin_encl2 _ (11403/2048) (iadd (-657802739/1000000000) (-1307808733/2000000000) (imul_py (-409909153/625000000) (-6558524607/10000000000) pt218.2 hd22.1 (by norm_num)) (imul_px (-9740471/5000000000) (9740471/5000000000) pt218.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3765960799/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1891449317/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-657802739/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1307808733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (703043101/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1429569587/10000000000) := imul_nn (703043101/5000000000) (1429569587/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-310732219/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-61036609/500000000) := imul_px (-310732219/2500000000) (-61036609/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-203048993/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-4815263/156250000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2094157141/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-323513947/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (719122462929340349403/16384000000000000000) := imul_nn (179759451146272014083/4096000000000000000) (719122462929340349403/16384000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3243893/524288) (3246731/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12677/2048) (1419/524288) (by norm_num) hx23
  have hc23r : (9954002877/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (497953969/500000000) := cos_encl2 _ (12677/2048) (isub (9954002877/10000000000) (497953969/500000000) (imul_nn (4978261447/5000000000) (9956559363/10000000000) pt219.1 hd23.1 (by norm_num)) (imul_nx (-2520017/10000000000) (2520017/10000000000) pt219.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-958036131/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904137311/10000000000) := sin_encl2 _ (12677/2048) (iadd (-958036131/10000000000) (-904137311/10000000000) (imul_py (-931088427/10000000000) (-186217003/2000000000) pt219.2 hd23.1 (by norm_num)) (imul_px (-3368463/1250000000) (3368463/1250000000) pt219.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9954002877/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (497953969/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-958036131/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-904137311/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1813935107/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (918614261/5000000000) := imul_nn (1813935107/10000000000) (918614261/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-176736347/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-164762501/10000000000) := imul_px (-176736347/10000000000) (-164762501/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (200347827/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (152905169/1000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-141930843/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-445583059/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (728883467936676793207/16384000000000000000) := imul_nn (364398830241417481661/8192000000000000000) (728883467936676793207/16384000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (523925/1048576) (529771/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1029/2048) (2923/1048576) (by norm_num) hx24
  have hc24r : (1750127319/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1097189857/1250000000) := cos_encl2 _ (1029/2048) (isub (1750127319/2000000000) (1097189857/1250000000) (imul_nn (8764060699/10000000000) (273877961/312500000) pt220.1 hd24.1 (by norm_num)) (imul_px (-1678013/1250000000) (1678013/1250000000) pt220.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4791217017/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840097137/10000000000) := sin_encl2 _ (1029/2048) (iadd (4791217017/10000000000) (4840097137/10000000000) (imul_nn (4815647721/10000000000) (4815666433/10000000000) pt220.2 hd24.1 (by norm_num)) (imul_px (-1526919/625000000) (1526919/625000000) pt220.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1750127319/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1097189857/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4791217017/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4840097137/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (62328641/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1582530123/10000000000) := imul_nn (62328641/400000000) (1582530123/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (85316663/1000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (109079793/1250000000) := imul_nn (85316663/1000000000) (109079793/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (63998879/250000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3111581813/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-708863429/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-227423473/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (738245951557902986551/16384000000000000000) := imul_nn (46134940119388055027/1024000000000000000) (738245951557902986551/16384000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (17553/16384) (17647/16384) hx25r (by norm_num)
  have hd25 := dtrig _ (275/256) (47/16384) (by norm_num) hx25
  have hc25r : (236947573/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197353623/2500000000) := cos_encl2 _ (275/256) (isub (236947573/500000000) (1197353623/2500000000) (imul_nn (2382086587/5000000000) (2382096389/5000000000) pt221.1 hd25.1 (by norm_num)) (imul_px (-12610857/5000000000) (12610857/5000000000) pt221.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2194619793/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (550365561/625000000) := sin_encl2 _ (275/256) (iadd (2194619793/2500000000) (550365561/625000000) (imul_nn (1758429197/2000000000) (8792182163/10000000000) pt221.2 hd25.1 (by norm_num)) (imul_px (-13666813/10000000000) (13666813/10000000000) pt221.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (236947573/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197353623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2194619793/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (550365561/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (825361507/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (422353149/5000000000) := imul_nn (825361507/10000000000) (422353149/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1528907579/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1553082553/10000000000) := imul_nn (1528907579/10000000000) (1553082553/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3385316667/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3956288111/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (111180721/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (643388661/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (747241182898895059969/16384000000000000000) := imul_nn (373576607145972792957/8192000000000000000) (747241182898895059969/16384000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1699019/1048576) (1704757/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (831/512) (2869/1048576) (by norm_num) hx26
  have hc26r : (-549591341/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-494942233/10000000000) := cos_encl2 _ (831/512) (isub (-549591341/10000000000) (-494942233/10000000000) (imul_py (-104453553/2000000000) (-522265809/10000000000) pt222.1 hd26.1 (by norm_num)) (imul_px (-3415447/1250000000) (3415447/1250000000) pt222.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9984886153/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (249694537/250000000) := sin_encl2 _ (831/512) (iadd (9984886153/10000000000) (249694537/250000000) (imul_nn (4993157563/5000000000) (9986352507/10000000000) pt222.2 hd26.1 (by norm_num)) (imul_nx (-1428973/10000000000) (1428973/10000000000) pt222.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-549591341/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-494942233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9984886153/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (249694537/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-94903281/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-84385487/10000000000) := imul_px (-94903281/10000000000) (-84385487/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (212797431/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1724687333/10000000000) := imul_nn (212797431/1250000000) (1724687333/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (1645206693/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (120996957/312500000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1813560169/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1184037997/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp169 rp170 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (755896889381433265921/16384000000000000000) := imul_nn (47237993861601751603/1024000000000000000) (755896889381433265921/16384000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252919/1048576) (2258825/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2203/1024) (2953/1048576) (by norm_num) hx27
  have hc27r : (-2754280581/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-546144411/1000000000) := cos_encl2 _ (2203/1024) (isub (-2754280581/5000000000) (-546144411/1000000000) (imul_py (-685626689/1250000000) (-68562397/125000000) pt223.1 hd27.1 (by norm_num)) (imul_px (-470953/200000000) (470953/200000000) pt223.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (2086504157/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8376943581/10000000000) := sin_encl2 _ (2203/1024) (iadd (2086504157/2500000000) (8376943581/10000000000) (imul_nn (334458541/400000000) (2090374171/2500000000) pt223.2 hd27.1 (by norm_num)) (imul_nx (-15446897/10000000000) (15446897/10000000000) pt223.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-2754280581/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-546144411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (2086504157/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8376943581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-932060387/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-456132787/5000000000) := imul_px (-932060387/10000000000) (-456132787/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (697048573/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (177174607/1250000000) := imul_nn (697048573/5000000000) (177174607/1250000000) hp27 hs27 (by norm_num)
  have hS27 : (2358352999/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (59192741/200000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (641531463/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (75709457/200000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp172 rp173 h1 h2
  have hx28r : (191036950670545298269/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (95529721525547409537/2048000000000000000) := imul_nn (191036950670545298269/4096000000000000000) (95529721525547409537/2048000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1393153/524288) (1396223/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (681/256) (1535/524288) (by norm_num) hx28
  have hc28r : (-1775372847/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-884971191/1000000000) := cos_encl2 _ (681/256) (isub (-1775372847/2000000000) (-884971191/1000000000) (imul_py (-8863307067/10000000000) (-4431634539/5000000000) pt224.1 hd28.1 (by norm_num)) (imul_px (-847323/625000000) (847323/625000000) pt224.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (575569769/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (465647763/1000000000) := sin_encl2 _ (681/256) (iadd (575569769/1250000000) (465647763/1000000000) (imul_nn (4630507967/10000000000) (926105563/2000000000) pt224.2 hd28.1 (by norm_num)) (imul_nx (-5189963/2000000000) (5189963/2000000000) pt224.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-1775372847/2000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-884971191/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (575569769/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (465647763/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-58913027/400000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-362332407/2500000000) := imul_px (-58913027/400000000) (-362332407/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (754094893/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (24143449/312500000) := imul_nn (754094893/10000000000) (24143449/312500000) hp28 hs28 (by norm_num)
  have hS28 : (221381831/2500000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (755153711/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (247609513/625000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2279031609/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-43509833/625000000) (-404713659/10000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (55451473379/10000000000) (15951343399/2500000000) hT hI28 (by norm_num)
  have e3 := icmul (-412391189/100000000) (-2536326849/625000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (13516197151/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (22819430353/10000000000) := iadd (13516197151/10000000000) (22819430353/10000000000) (iadd (54755316051/10000000000) (63400659937/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12394463927/10000000000) (21141814999/10000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-420196453/2000000000) (-1810644563/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (5278664251/2500000000) (169004143/78125000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-3713710907/5000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (106407013/500000000) := isub (-3713710907/5000000000) (106407013/500000000) (isub (1420510849/1000000000) (1452674829/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (662388931/10000000000) (135776117/2000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (10554843081/10000000000) (10814991963/10000000000) hT hi28 (by norm_num)
  have hY := iadd (2804308003/2500000000) (2873468137/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20617132309/10000000000) (-5071459487/2500000000) hT hr28 (by norm_num)
  have v2 := imul_py (-356115873/10000000000) (-344644931/10000000000) hM hi28 (by norm_num)
  have hYI := isub (-10136243689/5000000000) (-797188883/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-49051033699/250000000) (-490385235287/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (10934925079/10000000000) (6014916897/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (142145970127/5000000000) (288974487269/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (164919423/2000000000) (232353343/2500000000) hwi hi28 (by norm_num)
  have hZ := iadd (285116537369/10000000000) (289903900641/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-221473101/1250000000) (-1584831089/10000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-75792712353/5000000000) (-147918800613/10000000000) hw hi28 (by norm_num)
  have hZI := isub (29229403161/2000000000) (150000593617/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4308911/5000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (2259202947/1250000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2972400579/10000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (794425893/625000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4308911/5000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2972400579/10000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (69/128) (139/256) (229349/16384) (2783631/16777216) (4308911/5000000) (2972400579/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (139/256)) (h3 : (229349/16384) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229349/16384) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-117/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11515159/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (79486306357014650943/8192000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (79486306357014650943/8192000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3585849/1048576) (3587271/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (7005/2048) (711/1048576) (by norm_num) hx2
  have hc2r : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9611947193/10000000000) := cos_encl2 _ (7005/2048) (isub (-9615681719/10000000000) (-9611947193/10000000000) (imul_py (-4806907781/5000000000) (-192276267/200000000) pt225.1 hd2.1 (by norm_num)) (imul_nx (-1866157/10000000000) (1866157/10000000000) pt225.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-27456707/100000000) := sin_encl2 _ (7005/2048) (iadd (-275870887/1000000000) (-27456707/100000000) (imul_py (-1376095051/5000000000) (-688047367/2500000000) pt225.2 hd2.1 (by norm_num)) (imul_nx (-407423/625000000) (407423/625000000) pt225.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9611947193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-27456707/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1323537273/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6597226871/10000000000) := imul_px (-1323537273/2000000000) (-6597226871/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-118662089/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1884510199/10000000000) := imul_px (-118662089/625000000) (-1884510199/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (676462727/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3402773129/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-118662089/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1884510199/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2309925/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (125982814896764303561/8192000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (125982814896764303561/8192000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (737251/262144) (737821/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2881/1024) (285/262144) (by norm_num) hx3
  have hc3r : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463002147/10000000000) := cos_encl2 _ (2881/1024) (isub (-9470014897/10000000000) (-9463002147/10000000000) (imul_py (-236662783/250000000) (-2366626431/2500000000) pt226.1 hd3.1 (by norm_num)) (imul_px (-3503577/10000000000) (3503577/10000000000) pt226.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1616446927/5000000000) := sin_encl2 _ (2881/1024) (iadd (1606154089/5000000000) (1616446927/5000000000) (imul_nn (3222600063/10000000000) (3222601969/10000000000) pt226.2 hd3.1 (by norm_num)) (imul_nx (-2058377/2000000000) (2058377/2000000000) pt226.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9463002147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1616446927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5237844259/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5211550053/10000000000) := imul_px (-5237844259/10000000000) (-5211550053/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1769111387/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1788106429/10000000000) := imul_nn (1769111387/10000000000) (1788106429/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-14496333/78125000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-452194231/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-129482037/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-9640377/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3951755/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (158972612714135949171/8192000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (158972612714135949171/8192000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (145825/262144) (146527/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (571/1024) (351/262144) (by norm_num) hx4
  have hc4r : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (849226953/1000000000) := cos_encl2 _ (571/1024) (isub (264940353/312500000) (849226953/1000000000) (imul_nn (8485176609/10000000000) (8485184217/10000000000) pt227.1 hd4.1 (by norm_num)) (imul_px (-7085313/10000000000) (7085313/10000000000) pt227.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (530301973/1000000000) := sin_encl2 _ (571/1024) (iadd (5280292361/10000000000) (530301973/1000000000) (imul_nn (5291653673/10000000000) (2645829209/5000000000) pt227.2 hd4.1 (by norm_num)) (imul_px (-355041/312500000) (355041/312500000) pt227.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (849226953/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (530301973/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3993909319/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1005578419/2500000000) := imul_nn (3993909319/10000000000) (1005578419/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (248747131/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1255872103/5000000000) := imul_nn (248747131/1000000000) (1255872103/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (427675739/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (138346047/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2357989273/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (603835109/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3500829/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (369122975778634418283/16384000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (369122975778634418283/16384000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (482309/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7539/2048) (187/131072) (by norm_num) hx5
  have hc5r : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2143002817/2500000000) := cos_encl2 _ (7539/2048) (isub (-8586679547/10000000000) (-2143002817/2500000000) (imul_py (-4289674887/5000000000) (-8579341041/10000000000) pt228.1 hd5.1 (by norm_num)) (imul_nx (-7329773/10000000000) (7329773/10000000000) pt228.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2562668741/5000000000) := sin_encl2 _ (7539/2048) (iadd (-2574911487/5000000000) (-2562668741/5000000000) (imul_py (-5137582843/10000000000) (-5137577613/10000000000) pt228.2 hd5.1 (by norm_num)) (imul_nx (-12240131/10000000000) (12240131/10000000000) pt228.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2143002817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2562668741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-90152321/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3577368931/10000000000) := imul_px (-90152321/250000000) (-3577368931/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2162738187/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-534740987/2500000000) := imul_px (-2162738187/10000000000) (-534740987/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-293542829/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1363832179/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (97625543/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (34547061/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (1585433/4194304) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (410938242507770974229/16384000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (410938242507770974229/16384000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1633607/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6383/1024) (441/262144) (by norm_num) hx6
  have hc6r : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497111527/2500000000) := cos_encl2 _ (6383/1024) (isub (4993378777/5000000000) (2497111527/2500000000) (imul_nn (2496898691/2500000000) (4993804449/5000000000) pt229.1 hd6.1 (by norm_num)) (imul_nx (-83721/1000000000) (83721/1000000000) pt229.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240430183/5000000000) := sin_encl2 _ (6383/1024) (iadd (-128616253/2500000000) (-240430183/5000000000) (imul_py (-248831521/5000000000) (-3887987/78125000) pt229.2 hd6.1 (by norm_num)) (imul_px (-1680197/1000000000) (1680197/1000000000) pt229.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2497111527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240430183/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (377496123/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1901060451/5000000000) := imul_nn (377496123/1000000000) (1901060451/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2447901/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-181763623/10000000000) := imul_px (-2447901/125000000) (-181763623/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (461449417/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2438288723/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-290497/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (18922573/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2916271/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (446292546775472769271/16384000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (446292546775472769271/16384000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1104565/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2159/1024) (843/524288) (by norm_num) hx7
  have hc7r : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-638370099/1250000000) := cos_encl2 _ (2159/1024) (isub (-5134589089/10000000000) (-638370099/1250000000) (imul_py (-5120778251/10000000000) (-512077163/1000000000) pt230.1 hd7.1 (by norm_num)) (imul_px (-6905419/5000000000) (6905419/5000000000) pt230.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (859762423/1000000000) := sin_encl2 _ (2159/1024) (iadd (8581145777/10000000000) (859762423/1000000000) (imul_nn (8589379451/10000000000) (2147347639/2500000000) pt230.2 hd7.1 (by norm_num)) (imul_nx (-4116837/5000000000) (4116837/5000000000) pt230.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-638370099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (859762423/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-449660969/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-71016701/400000000) := imul_px (-449660969/2500000000) (-71016701/400000000) hp7 hc7 (by norm_num)
  have hi7 : (1491603051/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3011743277/10000000000) := imul_nn (1491603051/5000000000) (3011743277/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (508603209/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (331435599/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (745656277/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1553178071/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5424629/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (476917838142514265449/16384000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (476917838142514265449/16384000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (260547/65536) (260797/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (4073/1024) (125/65536) (by norm_num) hx8
  have hc8r : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-669059471/1000000000) := cos_encl2 _ (4073/1024) (isub (-1343781869/2000000000) (-669059471/1000000000) (imul_py (-3352379063/5000000000) (-6704745929/10000000000) pt231.1 hd8.1 (by norm_num)) (imul_nx (-14151219/10000000000) (14151219/10000000000) pt231.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7406512073/10000000000) := sin_encl2 _ (4073/1024) (iadd (-3716051097/5000000000) (-7406512073/10000000000) (imul_py (-3709656941/5000000000) (-1483860077/2000000000) pt231.2 hd8.1 (by norm_num)) (imul_nx (-1598539/1250000000) (1598539/1250000000) pt231.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-669059471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7406512073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-547541511/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-692253/3200000) := imul_px (-547541511/2500000000) (-692253/3200000) hp8 hc8 (by norm_num)
  have hi8 : (-605661463/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1197385197/5000000000) := imul_px (-605661463/2500000000) (-1197385197/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-336312567/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1500419427/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (69997407/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (177896437/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5088571/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (125982814896817512529/4096000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (125982814896817512529/4096000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2948869/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11523/2048) (1019/524288) (by norm_num) hx9
  have hc9r : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7931853237/10000000000) := cos_encl2 _ (11523/2048) (isub (3954053089/5000000000) (7931853237/10000000000) (imul_nn (7919972227/10000000000) (1979996797/2500000000) pt232.1 hd9.1 (by norm_num)) (imul_nx (-11866049/10000000000) (11866049/10000000000) pt232.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6089822783/10000000000) := sin_encl2 _ (11523/2048) (iadd (-3060310353/5000000000) (-6089822783/10000000000) (imul_py (-6105227511/10000000000) (-3052607989/5000000000) pt232.2 hd9.1 (by norm_num)) (imul_px (-3078639/2000000000) (3078639/2000000000) pt232.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7931853237/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6089822783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (149909257/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2426490361/10000000000) := imul_nn (149909257/625000000) (2426490361/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-187240317/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-57720571/312500000) := imul_px (-187240317/1000000000) (-57720571/312500000) hp9 hs9 (by norm_num)
  have hS9 : (716985277/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (463035467/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-656211957/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-283868131/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4805637/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (52809558849287678539/1638400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (52809558849287678539/1638400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (856107/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (419/512) (2005/1048576) (by norm_num) hx10
  have hc10r : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (856019649/1250000000) := cos_encl2 _ (419/512) (isub (6820226809/10000000000) (856019649/1250000000) (imul_nn (6834185753/10000000000) (854274781/1250000000) pt233.1 hd10.1 (by norm_num)) (imul_px (-436217/312500000) (436217/312500000) pt233.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656661779/5000000000) := sin_encl2 _ (419/512) (iadd (7287174637/10000000000) (3656661779/5000000000) (imul_nn (912530303/1250000000) (7300255771/10000000000) pt233.2 hd10.1 (by norm_num)) (imul_px (-13067787/10000000000) (13067787/10000000000) pt233.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (856019649/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656661779/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1953574079/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (395859861/2000000000) := imul_nn (1953574079/10000000000) (395859861/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (417465163/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2113744739/10000000000) := imul_nn (417465163/2000000000) (2113744739/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (667639839/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2905370239/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (774901901/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (195654443/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1140817/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (274977441460409345233/8192000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (274977441460409345233/8192000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1127561/524288) (1129847/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4409/2048) (1143/524288) (by norm_num) hx11
  have hc11r : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1095806297/2000000000) := cos_encl2 _ (4409/2048) (isub (-1378866817/2500000000) (-1095806297/2000000000) (imul_py (-5497255909/10000000000) (-1374310711/2500000000) pt234.1 hd11.1 (by norm_num)) (imul_px (-18211359/10000000000) (18211359/10000000000) pt234.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8365437593/10000000000) := sin_encl2 _ (4409/2048) (iadd (834144861/1000000000) (8365437593/10000000000) (imul_nn (334137327/400000000) (2088363257/2500000000) pt234.2 hd11.1 (by norm_num)) (imul_nx (-2396913/2000000000) (2396913/2000000000) pt234.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1095806297/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8365437593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1514282173/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1490252557/10000000000) := imul_px (-1514282173/10000000000) (-1490252557/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (141800439/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2296747021/10000000000) := imul_nn (141800439/625000000) (2296747021/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1156277183/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (707558841/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (121748357/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (818754809/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1088173/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (569910855222013111987/16384000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (569910855222013111987/16384000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3532063/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6903/2048) (2273/1048576) (by norm_num) hx12
  have hc12r : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9733965847/10000000000) := cos_encl2 _ (6903/2048) (isub (-24359577/25000000) (-9733965847/10000000000) (imul_py (-1947781953/2000000000) (-4869443441/5000000000) pt235.1 hd12.1 (by norm_num)) (imul_nx (-984207/2000000000) (984207/2000000000) pt235.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249045853/10000000000) := sin_encl2 _ (6903/2048) (iadd (-572818323/2500000000) (-2249045853/10000000000) (imul_py (-7094257/31250000) (-454031381/2000000000) pt235.2 hd12.1 (by norm_num)) (imul_nx (-5277763/2500000000) (5277763/2500000000) pt235.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9733965847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2249045853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-510521259/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-78918329/312500000) := imul_px (-510521259/2000000000) (-78918329/312500000) hp12 hc12 (by norm_num)
  have hi12 : (-300124189/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-583493941/10000000000) := imul_px (-300124189/5000000000) (-583493941/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-174541139/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-555134423/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2443460547/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (538305059/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4167573/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (588268570184230920051/16384000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (588268570184230920051/16384000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4707111/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4599/1024) (2265/1048576) (by norm_num) hx13
  have hc13r : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355781/5000000000) := cos_encl2 _ (4599/1024) (isub (-34607277/156250000) (-1086355781/5000000000) (imul_py (-438758241/2000000000) (-438757217/2000000000) pt236.1 hd13.1 (by norm_num)) (imul_nx (-21074523/10000000000) (21074523/10000000000) pt236.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9751635373/10000000000) := sin_encl2 _ (4599/1024) (iadd (-610070977/625000000) (-9751635373/10000000000) (imul_py (-2439099221/2500000000) (-9756374121/10000000000) pt236.2 hd13.1 (by norm_num)) (imul_nx (-1184687/2500000000) (1184687/2500000000) pt236.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9751635373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-555728361/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-539716127/10000000000) := imul_px (-555728361/10000000000) (-539716127/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1224575339/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1211185821/5000000000) := imul_px (-1224575339/5000000000) (-1211185821/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1952057473/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1649984973/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-5690131/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (269153653/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2001603/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (7565814493621433471/204800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (7565814493621433471/204800000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5794979/1048576) (5799773/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11323/2048) (2397/1048576) (by norm_num) hx14
  have hc14r : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651320179/5000000000) := cos_encl2 _ (11323/2048) (isub (7271311261/10000000000) (3651320179/5000000000) (imul_nn (7286966289/10000000000) (728698533/1000000000) pt237.1 hd14.1 (by norm_num)) (imul_nx (-3913757/2500000000) (3913757/2500000000) pt237.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1366334101/2000000000) := sin_encl2 _ (11323/2048) (iadd (-1716250969/2500000000) (-1366334101/2000000000) (imul_py (-3424173069/5000000000) (-6848328243/10000000000) pt237.2 hd14.1 (by norm_num)) (imul_px (-8328869/5000000000) (8328869/5000000000) pt237.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3651320179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1366334101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (216875649/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (880269359/5000000000) := imul_nn (216875649/1250000000) (880269359/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-66201289/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-326020531/2000000000) := imul_px (-66201289/400000000) (-326020531/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-217052281/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (22110749/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-415180589/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-680474501/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (241001/1048576) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (621088605572375402579/16384000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (621088605572375402579/16384000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (109641/524288) (112055/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (433/2048) (1207/524288) (by norm_num) hx15
  have hc15r : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (391286329/400000000) := cos_encl2 _ (433/2048) (isub (2443117479/2500000000) (391286329/400000000) (imul_nn (1955460223/2000000000) (4888663513/5000000000) pt238.1 hd15.1 (by norm_num)) (imul_px (-4831199/10000000000) (4831199/10000000000) pt238.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (84842021/400000000) := sin_encl2 _ (433/2048) (iadd (1038013413/5000000000) (84842021/400000000) (imul_nn (1049267947/5000000000) (2098541457/10000000000) pt238.2 hd15.1 (by norm_num)) (imul_px (-5627267/2500000000) (5627267/2500000000) pt238.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (391286329/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (84842021/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2246069929/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1136104599/5000000000) := imul_nn (2246069929/10000000000) (1136104599/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (59643333/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (492679673/10000000000) := imul_nn (59643333/1250000000) (492679673/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (126813603/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2382762943/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-295893923/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-868269329/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (116351/524288) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (317945225428378086929/8192000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (317945225428378086929/8192000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1166387/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2283/2048) (2509/1048576) (by norm_num) hx16
  have hc16r : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2212768401/5000000000) := cos_encl2 _ (2283/2048) (isub (4382559683/10000000000) (2212768401/5000000000) (imul_nn (2202020969/5000000000) (4404054547/10000000000) pt239.1 hd16.1 (by norm_num)) (imul_px (-4296451/2000000000) (4296451/2000000000) pt239.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2247131959/2500000000) := sin_encl2 _ (2283/2048) (iadd (8967426363/10000000000) (2247131959/2500000000) (imul_nn (1122245531/1250000000) (8977989951/10000000000) pt239.2 hd16.1 (by norm_num)) (imul_px (-2107577/2000000000) (2107577/2000000000) pt239.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2212768401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2247131959/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (486293031/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (992819483/10000000000) := imul_nn (486293031/5000000000) (992819483/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (995034241/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (2016475279/10000000000) := imul_nn (995034241/5000000000) (2016475279/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (300160371/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1687791213/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (80649279/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (22964119/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (900667/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (162448661811433373831/4096000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (162448661811433373831/4096000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1028063/524288) (1030689/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (4021/2048) (1313/524288) (by norm_num) hx17
  have hc17r : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3802607677/10000000000) := cos_encl2 _ (4021/2048) (isub (-48111203/125000000) (-3802607677/10000000000) (imul_py (-1912878979/5000000000) (-3825745959/10000000000) pt240.1 hd17.1 (by norm_num)) (imul_px (-11569141/5000000000) (11569141/5000000000) pt240.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9248822131/10000000000) := sin_encl2 _ (4021/2048) (iadd (922963109/1000000000) (9248822131/10000000000) (imul_nn (9239212123/10000000000) (4619620549/5000000000) pt240.2 hd17.1 (by norm_num)) (imul_nx (-9581033/10000000000) (9581033/10000000000) pt240.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3802607677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9248822131/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-835694573/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-816555797/10000000000) := imul_px (-835694573/10000000000) (-816555797/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (49548293/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2008157659/10000000000) := imul_nn (49548293/250000000) (2008157659/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2165909137/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2559026629/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (278842451/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3156363609/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (109143/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (82862984037688966147/2048000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (82862984037688966147/2048000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2895373/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1415/512) (2547/1048576) (by norm_num) hx18
  have hc18r : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642674173/5000000000) := cos_encl2 _ (1415/512) (isub (-1162912663/1250000000) (-4642674173/5000000000) (imul_py (-1858867707/2000000000) (-1858862223/2000000000) pt241.1 hd18.1 (by norm_num)) (imul_px (-8962769/10000000000) (8962769/10000000000) pt241.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (148498549/400000000) := sin_encl2 _ (1415/512) (iadd (1833650391/5000000000) (148498549/400000000) (imul_nn (368987681/1000000000) (3689887697/10000000000) pt241.2 hd18.1 (by norm_num)) (imul_nx (-5644007/2500000000) (5644007/2500000000) pt241.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4642674173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (148498549/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-979347977/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-966482901/5000000000) := imul_px (-979347977/5000000000) (-966482901/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (381717881/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (195403423/2500000000) := imul_nn (381717881/5000000000) (195403423/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (207213183/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (626060827/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (221991267/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3937977301/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3391535/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (675304135432628030151/16384000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (675304135432628030151/16384000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3688863/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3605/1024) (2657/1048576) (by norm_num) hx19
  have hc19r : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9281261693/10000000000) := cos_encl2 _ (3605/1024) (isub (-9300038057/10000000000) (-9281261693/10000000000) (imul_py (-9290664789/10000000000) (-9290634961/10000000000) pt242.1 hd19.1 (by norm_num)) (imul_nx (-2343317/2500000000) (2343317/2500000000) pt242.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3675574367/10000000000) := sin_encl2 _ (3605/1024) (iadd (-232666857/625000000) (-3675574367/10000000000) (imul_py (-1849563989/5000000000) (-3699116101/10000000000) pt242.2 hd19.1 (by norm_num)) (imul_nx (-11770867/5000000000) (11770867/5000000000) pt242.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9281261693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3675574367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1901765393/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1876218549/10000000000) := imul_px (-1901765393/10000000000) (-1876218549/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-380624487/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-92877739/1250000000) := imul_px (-380624487/5000000000) (-92877739/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-169455221/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-625078861/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1395305649/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3194955389/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1649191/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp148 rp149 h1 h2
  have hx20r : (687068201207118235101/16384000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (687068201207118235101/16384000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (555247/131072) (555921/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (8681/2048) (337/131072) (by norm_num) hx20
  have hc20r : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4538207033/10000000000) := cos_encl2 _ (8681/2048) (isub (-91679677/200000000) (-4538207033/10000000000) (imul_py (-228055149/500000000) (-4561087903/10000000000) pt243.1 hd20.1 (by norm_num)) (imul_nx (-2288087/1000000000) (2288087/1000000000) pt243.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4443738017/5000000000) := sin_encl2 _ (8681/2048) (iadd (-891095961/1000000000) (-4443738017/5000000000) (imul_py (-889923253/1000000000) (-4449601557/5000000000) pt243.2 hd20.1 (by norm_num)) (imul_nx (-293177/250000000) (293177/250000000) pt243.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4538207033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4443738017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-911815519/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-892206453/10000000000) := imul_px (-911815519/10000000000) (-892206453/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-886254351/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-17472679/100000000) := imul_px (-886254351/5000000000) (-17472679/100000000) hp20 hs20 (by norm_num)
  have hS20 : (-2606367729/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-85694567/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (254525649/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1447687489/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1606075/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp151 rp152 h1 h2
  have hx21r : (698258176569213294869/16384000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (698258176569213294869/16384000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5158135/1048576) (5163785/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (315/64) (2825/1048576) (by norm_num) hx21
  have hc21r : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131620259/625000000) := cos_encl2 _ (315/64) (isub (2053211981/10000000000) (131620259/625000000) (imul_nn (4061649/19531250) (2079571837/10000000000) pt244.1 hd21.1 (by norm_num)) (imul_nx (-26352307/10000000000) (26352307/10000000000) pt244.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4887870581/5000000000) := sin_encl2 _ (315/64) (iadd (-611686371/625000000) (-4887870581/5000000000) (imul_py (-9781379299/10000000000) (-9781343799/10000000000) pt244.2 hd21.1 (by norm_num)) (imul_px (-5602637/10000000000) (5602637/10000000000) pt244.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131620259/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4887870581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (78621207/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (408022603/10000000000) := imul_nn (78621207/2000000000) (408022603/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1896226817/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-187165421/1000000000) := imul_px (-1896226817/10000000000) (-187165421/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1106630847/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-433585393/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-878124221/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-423966721/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3132031/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp154 rp155 h1 h2
  have hx22r : (708927495635060140177/16384000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (708927495635060140177/16384000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2920293/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11413/2048) (1435/524288) (by norm_num) hx22
  have hc22r : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598655977/10000000000) := cos_encl2 _ (11413/2048) (isub (3781463851/5000000000) (7598655977/10000000000) (imul_nn (7580777641/10000000000) (3790403019/5000000000) pt245.1 hd22.1 (by norm_num)) (imul_nx (-17849939/10000000000) (17849939/10000000000) pt245.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1625208811/2500000000) := sin_encl2 _ (11413/2048) (iadd (-3271178847/5000000000) (-1625208811/2500000000) (imul_py (-1630402171/2500000000) (-3260792127/5000000000) pt245.2 hd22.1 (by norm_num)) (imul_px (-2074901/1000000000) (2074901/1000000000) pt245.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598655977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1625208811/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1411874533/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1435778293/10000000000) := imul_nn (1411874533/10000000000) (1435778293/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-123618903/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-242719859/2000000000) := imul_px (-123618903/1000000000) (-242719859/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-801387161/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-298563279/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2114313251/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-25586969/156250000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3057341/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp157 rp158 h1 h2
  have hx23r : (359561231464459058947/8192000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (359561231464459058947/8192000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6493449/1048576) (6499063/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (793/128) (2807/1048576) (by norm_num) hx23
  have hc23r : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311367687/312500000) := cos_encl2 _ (793/128) (isub (4979515847/5000000000) (311367687/312500000) (imul_nn (77823289/78125000) (4980708343/5000000000) pt246.1 hd23.1 (by norm_num)) (imul_nx (-1174649/5000000000) (1174649/5000000000) pt246.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-425464071/5000000000) := sin_encl2 _ (793/128) (iadd (-113032999/1250000000) (-425464071/5000000000) (imul_py (-21939941/250000000) (-438797247/5000000000) pt246.2 hd23.1 (by norm_num)) (imul_px (-1666647/625000000) (1666647/625000000) pt246.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (311367687/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-425464071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1814851517/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (229761637/1250000000) := imul_nn (1814851517/10000000000) (229761637/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-20852073/1250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-77533051/5000000000) := imul_px (-20852073/1250000000) (-77533051/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (253366089/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1539529817/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-456225967/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-896316059/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (746875/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp160 rp161 h1 h2
  have hx24r : (728883467936254332349/16384000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (728883467936254332349/16384000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (529697/1048576) (535263/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (65/128) (2783/1048576) (by norm_num) hx24
  have hc24r : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4375504479/5000000000) := cos_encl2 _ (65/128) (isub (4362583197/5000000000) (4375504479/5000000000) (imul_nn (8738072287/10000000000) (1747620613/2000000000) pt247.1 hd24.1 (by norm_num)) (imul_px (-12905893/10000000000) (12905893/10000000000) pt247.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (977172221/2000000000) := sin_encl2 _ (65/128) (iadd (4839460803/10000000000) (977172221/2000000000) (imul_nn (486265239/1000000000) (2431334759/5000000000) pt247.2 hd24.1 (by norm_num)) (imul_px (-23191587/10000000000) (23191587/10000000000) pt247.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4375504479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (977172221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (62147223/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1577750559/10000000000) := imul_nn (62147223/400000000) (1577750559/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (430878673/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (880889293/10000000000) := imul_nn (430878673/5000000000) (880889293/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2567144931/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (389660047/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1419372489/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-36469713/400000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2922011/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (739747/4194304) := rpow_mid 25 (by norm_num) rp163 rp164 h1 h2
  have hx25r : (92280743944685037043/2048000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (92280743944685037043/2048000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (282127/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1105/1024) (753/262144) (by norm_num) hx25
  have hc25r : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4746527353/10000000000) := cos_encl2 _ (1105/1024) (isub (2347932163/5000000000) (4746527353/10000000000) (imul_nn (47211861/100000000) (4721205579/10000000000) pt248.1 hd25.1 (by norm_num)) (imul_px (-12660887/5000000000) (12660887/5000000000) pt248.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2207225357/2500000000) := sin_encl2 _ (1105/1024) (iadd (8801742043/10000000000) (2207225357/2500000000) (imul_nn (8815303551/10000000000) (110191749/125000000) pt248.2 hd25.1 (by norm_num)) (imul_px (-3390377/2500000000) (3390377/2500000000) pt248.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4746527353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (2207225357/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (408928609/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (418571159/5000000000) := imul_nn (408928609/5000000000) (418571159/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1532959167/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1557148301/10000000000) := imul_nn (1532959167/10000000000) (1557148301/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3385002149/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1977211347/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (56793339/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (161351369/2500000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (1430221/8388608) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2897085/16777216) := rpow_mid 26 (by norm_num) rp166 rp167 h1 h2
  have hx26r : (747241182898472140413/16384000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (747241182898472140413/16384000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1704649/1048576) (1710391/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3335/2048) (2871/1048576) (by norm_num) hx26
  have hc26r : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548560901/10000000000) := cos_encl2 _ (3335/2048) (isub (-603232157/10000000000) (-548560901/10000000000) (imul_py (-575897609/10000000000) (-575895449/10000000000) pt249.1 hd26.1 (by norm_num)) (imul_px (-6833637/2500000000) (6833637/2500000000) pt249.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984980133/10000000000) := sin_encl2 _ (3335/2048) (iadd (1996357819/2000000000) (9984980133/10000000000) (imul_nn (9983365903/10000000000) (399336133/400000000) pt249.2 hd26.1 (by norm_num)) (imul_nx (-197101/1250000000) (197101/1250000000) pt249.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-548560901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9984980133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-52082981/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-23381809/2500000000) := imul_px (-52082981/5000000000) (-23381809/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1701851413/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1724203597/10000000000) := imul_nn (1701851413/10000000000) (1724203597/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3280836187/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1930447729/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1815438091/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2369609073/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2802423/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2838741/16777216) := rpow_mid 27 (by norm_num) rp169 rp170 h1 h2
  have hx27r : (94487111172626264627/2048000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (94487111172626264627/2048000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1129307/524288) (1132197/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4417/2048) (1445/524288) (by norm_num) hx27
  have hc27r : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5506859807/10000000000) := cos_encl2 _ (4417/2048) (isub (-5552808311/10000000000) (-5506859807/10000000000) (imul_py (-5529844561/10000000000) (-5529823557/10000000000) pt250.1 hd27.1 (by norm_num)) (imul_px (-18371/8000000) (18371/8000000) pt250.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2086789151/2500000000) := sin_encl2 _ (4417/2048) (iadd (8316643139/10000000000) (2086789151/2500000000) (imul_nn (520742753/625000000) (1666383139/2000000000) pt250.2 hd27.1 (by norm_num)) (imul_nx (-15240909/10000000000) (15240909/10000000000) pt250.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5506859807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (2086789151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-939547099/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-183970339/2000000000) := imul_px (-939547099/10000000000) (-183970339/2000000000) hp27 hc27 (by norm_num)
  have hi27 : (694595337/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (282471367/2000000000) := imul_nn (694595337/5000000000) (282471367/2000000000) hp27 hs27 (by norm_num)
  have hS27 : (18291321/78125000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (2941043763/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (640925753/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (945491477/2500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (686907/4194304) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2783631/16777216) := rpow_mid 28 (by norm_num) rp172 rp173 h1 h2
  have hx28r : (382118886101977949021/8192000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (382118886101977949021/8192000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2792431/1048576) (2798609/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (1365/512) (3089/1048576) (by norm_num) hx28
  have hc28r : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8876760337/10000000000) := cos_encl2 _ (1365/512) (isub (-8903774611/10000000000) (-8876760337/10000000000) (imul_py (-8890286763/10000000000) (-1778049637/2000000000) pt251.1 hd28.1 (by norm_num)) (imul_px (-1685981/1250000000) (1685981/1250000000) pt251.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (115117627/250000000) := sin_encl2 _ (1365/512) (iadd (227615271/500000000) (115117627/250000000) (imul_nn (1144623829/2500000000) (286157199/625000000) pt251.2 hd28.1 (by norm_num)) (imul_nx (-3273737/1250000000) (3273737/1250000000) pt251.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8876760337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (115117627/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1477290573/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1453759387/10000000000) := imul_px (-1477290573/10000000000) (-1453759387/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (74553739/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (152800081/2000000000) := imul_nn (74553739/1000000000) (152800081/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (172799703/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (185910547/1250000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (790033231/2000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4545966313/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-685545143/10000000000) (-394874321/10000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (3455988531/625000000) (31821764191/5000000000) hT hI28 (by norm_num)
  have e3 := icmul (-10341034011/2500000000) (-10176315709/2500000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (13246135309/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (901735649/400000000) := iadd (13246135309/10000000000) (901735649/400000000) (iadd (54610271353/10000000000) (63248654061/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1511819423/1250000000) (1301373829/625000000) hT hS28 (by norm_num)
  have f2 := imul_py (-523851587/2500000000) (-2888559/16000000) hM hI28 (by norm_num)
  have f3 := icmul (521876173/250000000) (1069600567/500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-7492106581/10000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (510585173/2500000000) := isub (-7492106581/10000000000) (510585173/2500000000) (isub (13899904759/10000000000) (5729346903/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (139/256) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (664413469/10000000000) (5319833/78125000) hM hr28 (by norm_num)
  have u2 := imul_nn (2609073713/2500000000) (1069600567/1000000000) hT hi28 (by norm_num)
  have hY := iadd (11100708321/10000000000) (5688472147/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10341034011/5000000000) (-1271889731/625000000) hT hr28 (by norm_num)
  have v2 := imul_py (-352156437/10000000000) (-68146777/2000000000) hM hi28 (by norm_num)
  have hYI := isub (-20341334137/10000000000) (-19998079259/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2502746583/10000000000) (-1231842041/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962502746583/10000000000) (-981001142729/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10936212539/10000000000) (77/64) hT h2s (by norm_num)
  have g1 := imul_nx (14261396199/500000000) (144959340351/5000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (163067107/2000000000) (229796997/2500000000) hwi hi28 (by norm_num)
  have hZ := iadd (57208651903/2000000000) (29083786869/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1777365221/10000000000) (-1589862163/10000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-149935289321/10000000000) (-146274606307/10000000000) hw hi28 (by norm_num)
  have hZI := isub (72248620543/5000000000) (74172713579/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4204491193/5000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (446465649/250000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (73424609/250000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (12654512009/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4204491193/5000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (73424609/250000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (69/128) (139/256) (14) (2783631/16777216) (4204491193/5000000000) (73424609/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3303108199/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6583960697/10000000000) := imul_px (-3303108199/5000000000) (-6583960697/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-117338221/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5802637/31250000) := imul_px (-117338221/625000000) (-5802637/31250000) hp2 hs2 (by norm_num)
  have hS2 : (1696891801/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3416039303/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-117338221/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5802637/31250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5208340443/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-517888847/1000000000) := imul_px (-5208340443/10000000000) (-517888847/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (111386771/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (72423031/400000000) := imul_nn (111386771/625000000) (72423031/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-1814556841/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1762849167/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-119029/12500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-9253613/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3984379827/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4017553541/10000000000) := imul_nn (3984379827/10000000000) (4017553541/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (61167683/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1239362647/5000000000) := imul_nn (61167683/250000000) (1239362647/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1084911493/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1127352187/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (58787103/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2432457229/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3600000353/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-222839977/625000000) := imul_px (-3600000353/10000000000) (-222839977/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-532879833/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2097850851/10000000000) := imul_px (-532879833/2500000000) (-2097850851/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1430177367/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-655367629/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (54991197/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (167303189/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (187340037/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1887238059/5000000000) := imul_nn (187340037/500000000) (1887238059/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-56866187/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-202632557/10000000000) := imul_px (-56866187/2500000000) (-202632557/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2316623373/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (123187043/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-187499/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (131973821/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt108.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1767084797/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-866678711/5000000000) := imul_px (-1767084797/10000000000) (-866678711/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1485600587/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (60117829/200000000) := imul_nn (1485600587/5000000000) (60117829/200000000) hp7 hs7 (by norm_num)
  have hS7 : (34346161/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (365191719/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1481850607/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3137865271/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-549015843/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2161710487/10000000000) := imul_px (-549015843/2500000000) (-2161710487/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2388510113/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2353943203/10000000000) := imul_px (-2388510113/10000000000) (-2353943203/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-411631199/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1431327049/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (575191101/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (195980517/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1179198839/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (95713077/400000000) := imul_nn (1179198839/5000000000) (95713077/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-940871181/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-369572157/2000000000) := imul_px (-940871181/5000000000) (-369572157/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (355936441/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (240374969/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1306551261/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1063938717/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1950957363/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1985183867/10000000000) := imul_nn (1950957363/10000000000) (1985183867/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1023204339/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (520182769/2500000000) := imul_nn (1023204339/5000000000) (520182769/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (532566049/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2946683743/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (739857417/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1016792359/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-740644563/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1448733353/10000000000) := imul_px (-740644563/5000000000) (-1448733353/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1129956709/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1146685043/5000000000) := imul_nn (1129956709/5000000000) (1146685043/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1181541119/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (149795039/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (599954167/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (662032489/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt123.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-506992283/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1252864493/5000000000) := imul_px (-506992283/2000000000) (-1252864493/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-286876601/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-109394907/2000000000) := imul_px (-286876601/5000000000) (-109394907/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-169177537/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-251944649/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2426017633/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (276318791/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-581710947/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-554608903/10000000000) := imul_px (-581710947/10000000000) (-554608903/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1210051877/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1195460371/5000000000) := imul_px (-1210051877/5000000000) (-1195460371/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1935131243/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1562387499/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (5913879/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (11633349/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (847957041/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1728679531/10000000000) := imul_nn (847957041/5000000000) (1728679531/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-830283427/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-203484881/1250000000) := imul_px (-830283427/5000000000) (-203484881/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-239217161/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (2598313/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-66186119/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-31390297/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt132.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1113355933/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2254510963/10000000000) := imul_nn (1113355933/5000000000) (2254510963/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (55282401/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (467142659/10000000000) := imul_nn (55282401/1250000000) (467142659/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (397498941/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (484160599/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1212393767/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-788469221/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (979744711/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (504458337/5000000000) := imul_nn (979744711/10000000000) (504458337/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1955332447/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1985978649/10000000000) := imul_nn (1955332447/10000000000) (1985978649/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (370904927/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3429719669/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18573467/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (299377357/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt138.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-807959911/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-77979607/1000000000) := imul_px (-807959911/10000000000) (-77979607/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (196766613/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1997388013/10000000000) := imul_nn (196766613/1000000000) (1997388013/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (431855901/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2649923599/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (271060481/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3194897441/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt141.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt141.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt141.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt141.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1929594853/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1900214883/10000000000) := imul_px (-1929594853/10000000000) (-1900214883/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (386253321/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (400115161/5000000000) := imul_nn (386253321/5000000000) (400115161/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (57421163/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (187427179/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (870777863/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3995127763/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt144.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-945380647/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1861893859/10000000000) := imul_px (-945380647/5000000000) (-1861893859/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-367154461/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-353553433/5000000000) := imul_px (-367154461/5000000000) (-353553433/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-830538321/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1112185143/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (274880253/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3288020897/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt147.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt147.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt147.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt147.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-926995127/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-89841411/1000000000) := imul_px (-926995127/10000000000) (-89841411/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-871627971/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1713559403/10000000000) := imul_px (-871627971/5000000000) (-1713559403/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2588071769/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-2010599253/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (251386647/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (787230747/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt150.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt150.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt150.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt150.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (45068117/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (383830387/10000000000) := imul_nn (45068117/1250000000) (383830387/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-469882733/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-463386827/2500000000) := imul_px (-469882733/2500000000) (-463386827/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2227526833/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-813384433/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-109248043/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-139542907/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt153.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt153.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt153.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt153.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (137642429/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1406122953/10000000000) := imul_nn (137642429/1000000000) (1406122953/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1242687389/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1213250189/10000000000) := imul_px (-1242687389/10000000000) (-1213250189/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-851102543/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-220645913/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2116671733/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1492336003/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt156.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt156.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt156.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt156.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (44748799/250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (453501737/2500000000) := imul_nn (44748799/250000000) (453501737/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-48386793/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-43004437/2500000000) := imul_px (-48386793/2500000000) (-43004437/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (938849417/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (318672207/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-462043781/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1664353751/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt159.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt159.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt159.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt159.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (77171447/500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1571799759/10000000000) := imul_nn (77171447/500000000) (1571799759/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (20664009/250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (21342697/250000000) := imul_nn (20664009/250000000) (21342697/250000000) hp24 hs24 (by norm_num)
  have hS24 : (2482278357/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1582580397/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-296731709/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-810645871/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (23062038206739564019/512000000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (69499/65536) (70213/65536) hx25r (by norm_num)
  have hd25 := dtrig _ (2183/2048) (357/65536) (by norm_num) hx25
  have hc25r : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442343571/5000000000) := cos_encl2 _ (2183/2048) (isub (1197315167/2500000000) (2442343571/5000000000) (imul_nn (4836938021/10000000000) (4837009789/10000000000) pt162.1 hd25.1 (by norm_num)) (imul_px (-47677353/10000000000) (47677353/10000000000) pt162.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8778682261/10000000000) := sin_encl2 _ (2183/2048) (iadd (1745170853/2000000000) (8778682261/10000000000) (imul_nn (8752203333/10000000000) (8752333193/10000000000) pt162.2 hd25.1 (by norm_num)) (imul_px (-6587267/2500000000) (6587267/2500000000) pt162.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2442343571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8778682261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (411850561/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (850745081/10000000000) := imul_nn (411850561/5000000000) (850745081/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (375188179/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1528945567/10000000000) := imul_nn (375188179/2500000000) (1528945567/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3305979479/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (32127247/80000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (17094171/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (44893731/625000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2860447/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (186744319269723119229/4096000000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687333/1048576) (1699035/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3307/2048) (5851/1048576) (by norm_num) hx26
  have hc26r : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47950469/1250000000) := cos_encl2 _ (3307/2048) (isub (-495101799/10000000000) (-47950469/1250000000) (imul_py (-109839049/2500000000) (-87869871/2000000000) pt165.1 hd26.1 (by norm_num)) (imul_px (-55745603/10000000000) (55745603/10000000000) pt165.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (999279523/1000000000) := sin_encl2 _ (3307/2048) (iadd (998773653/1000000000) (999279523/1000000000) (imul_nn (1998037623/2000000000) (1998068729/2000000000) pt165.2 hd26.1 (by norm_num)) (imul_nx (-490317/2000000000) (490317/2000000000) pt165.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47950469/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (999279523/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-84412841/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-3228783/500000000) := imul_px (-84412841/10000000000) (-3228783/500000000) hp26 hc26 (by norm_num)
  have hi26 : (840665241/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (170373089/1000000000) := imul_nn (840665241/5000000000) (170373089/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (1610783319/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (790266043/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1698424653/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1211015293/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (700607/4194304) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (23613435206089495091/512000000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241401/1048576) (2252935/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4389/2048) (5767/1048576) (by norm_num) hx27
  have hc27r : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-536910077/1000000000) := cos_encl2 _ (4389/2048) (isub (-5461654101/10000000000) (-536910077/1000000000) (imul_py (-1353854597/2500000000) (-5415336483/10000000000) pt168.1 hd27.1 (by norm_num)) (imul_px (-46235713/10000000000) (46235713/10000000000) pt168.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1054565241/1250000000) := sin_encl2 _ (4389/2048) (iadd (4188413457/5000000000) (1054565241/1250000000) (imul_nn (262706589/312500000) (4203368997/5000000000) pt168.2 hd27.1 (by norm_num)) (imul_nx (-14891967/5000000000) (14891967/5000000000) pt168.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-536910077/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1054565241/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-912302279/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-885368583/10000000000) := imul_px (-912302279/10000000000) (-885368583/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (138134479/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (704608717/5000000000) := imul_nn (138134479/1000000000) (704608717/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (2309264359/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (95811301/312500000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3079769443/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (191562401/500000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2747633/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47759237667662782593/1024000000000000000) := imul_nn (95495982954828972893/2048000000000000000) (47759237667662782593/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (21677/8192) (21771/8192) hx28r (by norm_num)
  have hd28 := dtrig _ (5431/2048) (47/8192) (by norm_num) hx28
  have hc28r : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8797431983/10000000000) := cos_encl2 _ (5431/2048) (isub (-4425776547/5000000000) (-8797431983/10000000000) (imul_py (-4412282579/5000000000) (-8824419919/10000000000) pt171.1 hd28.1 (by norm_num)) (imul_px (-843373/312500000) (843373/312500000) pt171.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (950913807/2000000000) := sin_encl2 _ (5431/2048) (iadd (2326616587/5000000000) (950913807/2000000000) (imul_nn (2351931197/5000000000) (940787963/2000000000) pt171.2 hd28.1 (by norm_num)) (imul_nx (-2531461/500000000) (2531461/500000000) pt171.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8797431983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (950913807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-7248169/50000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1422135311/10000000000) := imul_px (-7248169/50000000) (-1422135311/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (376105619/5000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (389331901/5000000000) := imul_nn (376105619/5000000000) (389331901/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (859630559/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1643826321/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3831980681/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2304955911/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2660545/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2695777/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3088780057297459239/65536000000000000) := imul_nn (24125411885910063547/512000000000000000) (3088780057297459239/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1644889/524288) (1650855/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6437/2048) (2983/524288) (by norm_num) hx29
  have hc29r : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999974343/1000000000) := cos_encl2 _ (6437/2048) (isub (-312502281/312500000) (-999974343/1000000000) (imul_py (-9999989141/10000000000) (-9999827281/10000000000) pt174.1 hd29.1 (by norm_num)) (imul_nx (-83851/10000000000) (83851/10000000000) pt174.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (21079433/5000000000) := sin_encl2 _ (6437/2048) (iadd (-7163367/1000000000) (21079433/5000000000) (imul_py (-7368761/5000000000) (-7368641/5000000000) pt174.2 hd29.1 (by norm_num)) (imul_nx (-14224037/2500000000) (14224037/2500000000) pt174.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-999974343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (21079433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-803410017/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1585767709/10000000000) := imul_px (-803410017/5000000000) (-1585767709/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-5755079/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (3387061/5000000000) := imul_px (-5755079/5000000000) (3387061/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-29887579/400000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (14514653/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3820470523/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (577085743/1250000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2611673/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (165413/1048576) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (194946430324675516253/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389984692978867778677/8192000000000000000) := imul_nn (194946430324675516253/4096000000000000000) (389984692978867778677/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3787499/1048576) (3799317/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7409/2048) (5909/1048576) (by norm_num) hx30
  have hc30r : (-356551797/400000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4431000417/5000000000) := cos_encl2 _ (7409/2048) (isub (-356551797/400000000) (-4431000417/5000000000) (imul_py (-4443984221/5000000000) (-8887827317/10000000000) pt177.1 hd30.1 (by norm_num)) (imul_nx (-25826483/10000000000) (25826483/10000000000) pt177.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-463309999/1000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-906571033/2000000000) := sin_encl2 _ (7409/2048) (iadd (-463309999/1000000000) (-906571033/2000000000) (imul_py (-4583013963/10000000000) (-572867649/1250000000) pt177.2 hd30.1 (by norm_num)) (imul_nx (-50086027/10000000000) (50086027/10000000000) pt177.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-356551797/400000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4431000417/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-463309999/1000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-906571033/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-703076153/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-68976427/500000000) := imul_px (-703076153/5000000000) (-68976427/500000000) hp30 hc30 (by norm_num)
  have hi30 : (-5846977/80000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-705619779/10000000000) := imul_px (-5846977/80000000) (-705619779/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2153341781/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-165183741/1250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1544799199/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (782213233/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (1282629/8388608) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2599905/16777216) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31r : (196825844599420834083/4096000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12304512714174210929/256000000000000000) := imul_nn (196825844599420834083/4096000000000000000) (12304512714174210929/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4268629/1048576) (4280747/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (8349/2048) (6059/1048576) (by norm_num) hx31
  have hc31r : (-1496033923/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5891047431/10000000000) := cos_encl2 _ (8349/2048) (isub (-1496033923/2500000000) (-5891047431/10000000000) (imul_py (-47501129/80000000) (-2968770999/5000000000) pt180.1 hd31.1 (by norm_num)) (imul_nx (-46494567/10000000000) (46494567/10000000000) pt180.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-1616140231/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8011947727/10000000000) := sin_encl2 _ (8349/2048) (iadd (-1616140231/2000000000) (-8011947727/10000000000) (imul_py (-8046391607/10000000000) (-321850291/400000000) pt180.2 hd31.1 (by norm_num)) (imul_nx (-8577387/2500000000) (8577387/2500000000) pt180.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1496033923/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5891047431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-1616140231/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8011947727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-927340049/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-450374381/5000000000) := imul_px (-927340049/10000000000) (-450374381/5000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1252237281/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1225037157/10000000000) := imul_px (-1252237281/10000000000) (-1225037157/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-308068183/1000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-222221869/1000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1837361117/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (167876813/625000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2521103/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2555471/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32r : (198645584740717615943/4096000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (397384744351022921769/8192000000000000000) := imul_nn (198645584740717615943/4096000000000000000) (397384744351022921769/8192000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4734483/1048576) (4746733/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (9259/2048) (6125/1048576) (by norm_num) hx32
  have hc32r : (-244951409/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922443457/5000000000) := cos_encl2 _ (9259/2048) (isub (-244951409/1250000000) (-922443457/5000000000) (imul_py (-47556633/250000000) (-951116433/5000000000) pt183.1 hd32.1 (by norm_num)) (imul_nx (-1792061/312500000) (1792061/312500000) pt183.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4914256927/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-980612313/1000000000) := sin_encl2 _ (9259/2048) (iadd (-4914256927/5000000000) (-980612313/1000000000) (imul_py (-2454350559/2500000000) (-2454308687/2500000000) pt183.2 hd32.1 (by norm_num)) (imul_nx (-5555809/5000000000) (5555809/5000000000) pt183.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-244951409/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-922443457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4914256927/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-980612313/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-59696791/2000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-277230139/10000000000) := imul_px (-59696791/2000000000) (-277230139/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-374264749/2500000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1473560717/10000000000) := imul_px (-374264749/2500000000) (-1473560717/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-675833157/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-2499448829/10000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (340302121/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1212468291/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (309879/2097152) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2513129/16777216) := rpow_mid 33 (by norm_num) rp252 rp253 h1 h2
  have hx33r : (50102330975129974411/1024000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (400913053505411602163/8192000000000000000) := imul_nn (50102330975129974411/1024000000000000000) (400913053505411602163/8192000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (324125/65536) (324899/65536) hx33r (by norm_num)
  have hd33 := dtrig _ (10141/2048) (387/65536) (by norm_num) hx33
  have hc33r : (2312535773/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2427315481/10000000000) := cos_encl2 _ (10141/2048) (isub (2312535773/10000000000) (2427315481/10000000000) (imul_nn (1184952483/5000000000) (148121643/625000000) pt186.1 hd33.1 (by norm_num)) (imul_nx (-57369193/10000000000) (57369193/10000000000) pt186.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-1945820899/2000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9700945323/10000000000) := sin_encl2 _ (10141/2048) (iadd (-1945820899/2000000000) (-9700945323/10000000000) (imul_py (-9715109603/10000000000) (-1942988043/2000000000) pt186.2 hd33.1 (by norm_num)) (imul_px (-3498723/2500000000) (3498723/2500000000) pt186.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (2312535773/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (2427315481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-1945820899/2000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9700945323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (170852249/5000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (363597687/10000000000) := imul_nn (170852249/5000000000) (363597687/10000000000) hp33 hc33 (by norm_num)
  have hi33 : (-1457363049/10000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1433429353/10000000000) := imul_px (-1457363049/10000000000) (-1433429353/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-3037461287/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-1067925571/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-17454077/156250000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (-110480531/5000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (304861/2097152) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (2472721/16777216) := rpow_mid 34 (by norm_num) rp254 rp255 h1 h2
  have hx34r : (202120406189370163521/4096000000000000000) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (80867204822623457993/1638400000000000000) := imul_nn (202120406189370163521/4096000000000000000) (80867204822623457993/1638400000000000000) hT hL34 (by norm_num)
  have hx34 := ared 7 (351479/65536) (352265/65536) hx34r (by norm_num)
  have hd34 := dtrig _ (2749/512) (393/65536) (by norm_num) hx34
  have hc34r : (1211574401/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (3076483571/5000000000) := cos_encl2 _ (2749/512) (isub (1211574401/2000000000) (3076483571/5000000000) (imul_nn (1526341171/2500000000) (6105474463/10000000000) pt189.1 hd34.1 (by norm_num)) (imul_nx (-47492679/10000000000) (47492679/10000000000) pt189.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34r : (-397820477/500000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7883041691/10000000000) := sin_encl2 _ (2749/512) (iadd (-397820477/500000000) (-7883041691/10000000000) (imul_py (-494987301/625000000) (-1583930883/2000000000) pt189.2 hd34.1 (by norm_num)) (imul_px (-9153181/2500000000) (9153181/2500000000) pt189.1 hd34.2 (by norm_num)) (by norm_num))
  have hc34 : (1211574401/2000000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (3076483571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc34r; exact hc34r
  have hs34 : (-397820477/500000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-7883041691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs34r; exact hs34r
  have hr34 : (176125423/2000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (28339347/312500000) := imul_nn (176125423/2000000000) (28339347/312500000) hp34 hc34 (by norm_num)
  have hi34 : (-1172660647/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-35810947/312500000) := imul_px (-1172660647/10000000000) (-35810947/312500000) hp34 hs34 (by norm_num)
  have hS34 : (-539208543/2500000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-614496019/5000000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (-91588863/400000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (-683455683/5000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (2400531/16777216) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2434107/16777216) := rpow_mid 35 (by norm_num) rp256 rp257 h1 h2
  have hx35r : (40756376968066869681/819200000000000000) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (203829882039270676099/4096000000000000000) := imul_nn (40756376968066869681/819200000000000000) (203829882039270676099/4096000000000000000) hT hL35 (by norm_num)
  have hx35 := ared 7 (6049169/1048576) (6061679/1048576) hx35r (by norm_num)
  have hd35 := dtrig _ (11827/2048) (6255/1048576) (by norm_num) hx35
  have hc35r : (1741325497/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4382422933/5000000000) := cos_encl2 _ (11827/2048) (isub (1741325497/2000000000) (4382422933/5000000000) (imul_nn (8735658961/10000000000) (873581439/1000000000) pt192.1 hd35.1 (by norm_num)) (imul_nx (-7257869/2500000000) (7257869/2500000000) pt192.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35r : (-983778221/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240729109/500000000) := sin_encl2 _ (11827/2048) (iadd (-983778221/2000000000) (-240729109/500000000) (imul_py (-2433389969/5000000000) (-4866693347/10000000000) pt192.2 hd35.1 (by norm_num)) (imul_px (-52111167/10000000000) (52111167/10000000000) pt192.1 hd35.2 (by norm_num)) (by norm_num))
  have hc35 : (1741325497/2000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (4382422933/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc35r; exact hc35r
  have hs35 : (-983778221/2000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-240729109/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs35r; exact hs35r
  have hr35 : (1245768617/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (635819813/5000000000) := imul_nn (1245768617/10000000000) (635819813/5000000000) hp35 hc35 (by norm_num)
  have hi35 : (-356826403/5000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-688883887/10000000000) := imul_px (-356826403/5000000000) (-688883887/10000000000) hp35 hs35 (by norm_num)
  have hS35 : (-182213111/2000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (10661897/2500000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (-3003374381/10000000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (-2055795253/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2363831/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (1198579/8388608) := rpow_mid 36 (by norm_num) rp258 rp259 h1 h2
  have hx36r : (205396554995434463037/4096000000000000000) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (82177973000483959383/1638400000000000000) := imul_nn (205396554995434463037/4096000000000000000) (82177973000483959383/1638400000000000000) hT hL36 (by norm_num)
  have hx36 := ared 7 (6462731/1048576) (6475509/1048576) hx36r (by norm_num)
  have hd36 := dtrig _ (12635/2048) (6389/1048576) (by norm_num) hx36
  have hc36r : (496413603/500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1988457691/2000000000) := cos_encl2 _ (12635/2048) (isub (496413603/500000000) (1988457691/2000000000) (imul_nn (2483797011/2500000000) (9935372471/10000000000) pt195.1 hd36.1 (by norm_num)) (imul_nx (-432249/625000000) (432249/625000000) pt195.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36r : (-239120411/2000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-537254017/5000000000) := sin_encl2 _ (12635/2048) (iadd (-239120411/2000000000) (-537254017/5000000000) (imul_py (-56753279/500000000) (-1135044509/10000000000) pt195.2 hd36.1 (by norm_num)) (imul_px (-2421459/400000000) (2421459/400000000) pt195.1 hd36.2 (by norm_num)) (by norm_num))
  have hc36 : (496413603/500000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (1988457691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc36r; exact hc36r
  have hs36 : (-239120411/2000000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-537254017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs36r; exact hs36r
  have hr36 : (69942347/500000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (22196431/156250000) := imul_nn (69942347/500000000) (22196431/156250000) hp36 hc36 (by norm_num)
  have hi36 : (-42707429/2500000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-151393139/10000000000) := imul_px (-42707429/2500000000) (-151393139/10000000000) hp36 hs36 (by norm_num)
  have hS36 : (97556277/2000000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (365804793/2500000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (-3174204097/10000000000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (-275898549/1250000000) := SI_step 35 hI35 hi36 (by norm_num)
  have e1 := imul_py (-83592111/1250000000) (-11051297/500000000) hM hS36 (by norm_num)
  have e2 := imul_px (-2776774719/625000000) (-617721763/200000000) hT hI36 (by norm_num)
  have e3 := icmul (629481123/125000000) (199767879/39062500) (((36:ℕ)):ℝ) (by positivity) hr36 (by norm_num)
  have hPR : (657669681/1250000000) ≤ PRe 36 σ t ∧ PRe 36 σ t ≤ (10016731467/5000000000) := iadd (657669681/1250000000) (10016731467/5000000000) (iadd (-5637141549/1250000000) (-3110711409/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3412862017/5000000000) (20480245787/10000000000) hT hS36 (by norm_num)
  have f2 := imul_nx (12501653/125000000) (1450710467/10000000000) hM hI36 (by norm_num)
  have f3 := icmul (-384366861/625000000) (-1362538251/2500000000) (((36:ℕ)):ℝ) (by positivity) hi36 (by norm_num)
  have hPI : (10825166571/10000000000) ≤ PIm 36 σ t ∧ PIm 36 σ t ≤ (25629983323/10000000000) := isub (10825166571/10000000000) (25629983323/10000000000) (isub (5375013567/10000000000) (19480113547/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-649245607/10000000000) (-633852519/10000000000) hM hr36 (by norm_num)
  have u2 := imul_px (-2391052987/10000000000) (-2118505993/10000000000) hT hi36 (by norm_num)
  have hY := iadd (-1520149297/5000000000) (-172022407/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3914927249/2000000000) (19883320117/10000000000) hT hr36 (by norm_num)
  have v2 := imul_nx (4287501/625000000) (78074519/10000000000) hM hi36 (by norm_num)
  have hYI := isub (9748280863/5000000000) (19814720101/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-490394161679/2500000000) (-98030752927/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (6012792587/5000000000) (820119381/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-278656004417/10000000000) (-54852007503/2000000000) hw hr36 (by norm_num)
  have g2 := imul_px (-112080609/5000000000) (-45514777/2500000000) hwi hi36 (by norm_num)
  have hZ := iadd (-55776033127/2000000000) (-274442096623/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (841097651/5000000000) (932030631/5000000000) hwi hr36 (by norm_num)
  have g4 := imul_nx (3710295851/1250000000) (8377389537/2500000000) hw hi36 (by norm_num)
  have hZI := isub (-15913681423/5000000000) (-13909152773/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1198396153/2000000000) ≤ PRe2 36 σ t ∧ PRe2 36 σ t ≤ (3268489/1562500) := PRe2_encl 36 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (211033017/2500000000) ≤ PIm2 36 σ t ∧ PIm2 36 σ t ≤ (3163461647/2000000000) := PIm2_encl 36 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1198396153/2000000000)^2 ≤ PRe2 36 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (211033017/2500000000)^2 ≤ PIm2 36 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 36 σ t (139/256) (35/64) (114661/8192) (1198579/8388608) (1198396153/2000000000) (211033017/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp36.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (229349/16384)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (229349/16384) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (79486306357223358533/8192000000000000000) := imul_nn (39738474435038552127/4096000000000000000) (79486306357223358533/8192000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (896049/262144) (896463/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3501/1024) (207/262144) (by norm_num) hx2
  have hc2r : (-4809999449/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192313433/200000000) := cos_encl2 _ (3501/1024) (isub (-4809999449/5000000000) (-192313433/200000000) (imul_py (-4808918387/5000000000) (-4808916887/5000000000) pt198.1 hd2.1 (by norm_num)) (imul_nx (-540531/2500000000) (540531/2500000000) pt198.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-686424767/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2730508909/10000000000) := sin_encl2 _ (3501/1024) (iadd (-686424767/2500000000) (-2730508909/10000000000) (imul_py (-85565763/312500000) (-2738103561/10000000000) pt198.2 hd2.1 (by norm_num)) (imul_nx (-1898663/2500000000) (1898663/2500000000) pt198.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4809999449/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192313433/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-686424767/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2730508909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6602756083/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6581937359/10000000000) := imul_px (-6602756083/10000000000) (-6581937359/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1884530489/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-93451811/500000000) := imul_px (-1884530489/10000000000) (-93451811/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3397243917/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3418062641/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1884530489/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-93451811/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (251965629793946251651/16384000000000000000) := imul_nn (62983991815433648329/4096000000000000000) (251965629793946251651/16384000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2949087/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2879/1024) (991/1048576) (by norm_num) hx3
  have hc3r : (-1892652449/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378285271/400000000) := cos_encl2 _ (2879/1024) (isub (-1892652449/2000000000) (-378285271/400000000) (imul_py (-9460199123/10000000000) (-9460194897/10000000000) pt199.1 hd3.1 (by norm_num)) (imul_px (-1531561/5000000000) (1531561/5000000000) pt199.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3232142889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1625012921/5000000000) := sin_encl2 _ (2879/1024) (iadd (3232142889/10000000000) (1625012921/5000000000) (imul_nn (3241083641/10000000000) (324108509/1000000000) pt199.2 hd3.1 (by norm_num)) (imul_nx (-558797/625000000) (558797/625000000) pt199.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1892652449/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-378285271/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3232142889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1625012921/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2605848059/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5186013587/10000000000) := imul_px (-2605848059/5000000000) (-5186013587/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1772412327/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1789884569/10000000000) := imul_nn (1772412327/10000000000) (1789884569/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1814452201/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-883975473/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-56059081/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-79151651/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15897261271434488611/819200000000000000) := imul_nn (79476948870130421619/4096000000000000000) (15897261271434488611/819200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (72613/131072) (72923/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (1137/2048) (155/131072) (by norm_num) hx4
  have hc4r : (2122959723/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2126077793/2500000000) := cos_encl2 _ (1137/2048) (isub (2122959723/2500000000) (2126077793/2500000000) (imul_nn (424903603/500000000) (2124519501/2500000000) pt200.1 hd4.1 (by norm_num)) (imul_px (-389573/625000000) (389573/625000000) pt200.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1052174749/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2640488171/5000000000) := sin_encl2 _ (1137/2048) (iadd (1052174749/2000000000) (2640488171/5000000000) (imul_nn (3294327/6250000) (5270926887/10000000000) pt200.2 hd4.1 (by norm_num)) (imul_px (-2009891/2000000000) (2009891/2000000000) pt200.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2122959723/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2126077793/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1052174749/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2640488171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3978780981/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4006263669/10000000000) := imul_nn (3978780981/10000000000) (4006263669/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (492987789/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2487795099/10000000000) := imul_nn (492987789/2000000000) (2487795099/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (108216439/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2238312723/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2352820783/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (301080431/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36912297577905252151/1638400000000000000) := imul_nn (184539760477499361387/8192000000000000000) (36912297577905252151/1638400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3855895/1048576) (3858921/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3767/1024) (1513/1048576) (by norm_num) hx5
  have hc5r : (-8599249941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8584475353/10000000000) := cos_encl2 _ (3767/1024) (isub (-8599249941/10000000000) (-8584475353/10000000000) (imul_py (-107398339/125000000) (-4295929087/5000000000) pt201.1 hd5.1 (by norm_num)) (imul_nx (-7382821/10000000000) (7382821/10000000000) pt201.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-128225479/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2552109631/5000000000) := sin_encl2 _ (3767/1024) (iadd (-128225479/250000000) (-2552109631/5000000000) (imul_py (-1637319/3200000) (-5116616547/10000000000) pt201.2 hd5.1 (by norm_num)) (imul_nx (-2479457/2000000000) (2479457/2000000000) pt201.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8599249941/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8584475353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-128225479/250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2552109631/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1794369523/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3560117791/10000000000) := imul_px (-1794369523/5000000000) (-3560117791/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2140501957/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2116800509/10000000000) := imul_px (-2140501957/10000000000) (-2116800509/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-712205133/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-330451267/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (106159413/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (291842939/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (82187648501637861361/3276800000000000000) := imul_nn (205444932501050920981/8192000000000000000) (82187648501637861361/3276800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632845/262144) (1633715/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (1595/256) (435/262144) (by norm_num) hx6
  have hc6r : (9985219921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9986982411/10000000000) := cos_encl2 _ (1595/256) (isub (9985219921/10000000000) (9986982411/10000000000) (imul_nn (9986094291/10000000000) (9986108041/10000000000) pt202.1 hd6.1 (by norm_num)) (imul_nx (-87437/1000000000) (87437/1000000000) pt202.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543492319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-51034983/1000000000) := sin_encl2 _ (1595/256) (iadd (-543492319/10000000000) (-51034983/1000000000) (imul_py (-263460719/5000000000) (-526920711/10000000000) pt202.2 hd6.1 (by norm_num)) (imul_px (-16570881/10000000000) (16570881/10000000000) pt202.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9985219921/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9986982411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543492319/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-51034983/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (749611049/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3775049203/10000000000) := imul_nn (749611049/2000000000) (3775049203/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-25679807/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-19156507/1000000000) := imul_px (-25679807/1250000000) (-19156507/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2323644979/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (490648827/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (688037/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (100277869/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (111573136693972832799/4096000000000000000) := imul_nn (223120003600724150519/8192000000000000000) (111573136693972832799/4096000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (551331/262144) (552285/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4311/2048) (477/262144) (by norm_num) hx7
  have hc7r : (-5107051231/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1015144119/2000000000) := cos_encl2 _ (4311/2048) (isub (-5107051231/10000000000) (-1015144119/2000000000) (imul_py (-318211883/625000000) (-2545690849/5000000000) pt203.1 hd7.1 (by norm_num)) (imul_px (-15661103/10000000000) (15661103/10000000000) pt203.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8597564411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8616107357/10000000000) := sin_encl2 _ (4311/2048) (iadd (8597564411/10000000000) (8616107357/10000000000) (imul_nn (8606828759/10000000000) (8606843009/10000000000) pt203.2 hd7.1 (by norm_num)) (imul_nx (-2316087/2500000000) (2316087/2500000000) pt203.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5107051231/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1015144119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8597564411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8616107357/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1775450489/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1751195149/10000000000) := imul_px (-1775450489/10000000000) (-1751195149/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2966280907/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (599072589/2000000000) := imul_nn (2966280907/10000000000) (599072589/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (54819449/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (351024493/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2973161277/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1547820407/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (476917838142933056723/16384000000000000000) := imul_nn (238430846610444467561/8192000000000000000) (476917838142933056723/16384000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2082589/524288) (2084579/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8139/2048) (995/524288) (by norm_num) hx8
  have hc8r : (-1348822957/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3358014443/5000000000) := cos_encl2 _ (8139/2048) (isub (-1348822957/2000000000) (-3358014443/5000000000) (imul_py (-841259737/1250000000) (-269202631/400000000) pt204.1 hd8.1 (by norm_num)) (imul_nx (-14036889/10000000000) (14036889/10000000000) pt204.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7409126357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-115368253/156250000) := sin_encl2 _ (8139/2048) (iadd (-7409126357/10000000000) (-115368253/156250000) (imul_py (-1479270787/2000000000) (-3698170307/5000000000) pt204.2 hd8.1 (by norm_num)) (imul_nx (-6386211/5000000000) (6386211/5000000000) pt204.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348822957/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3358014443/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7409126357/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-115368253/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2180597447/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-538486721/2500000000) := imul_px (-2180597447/10000000000) (-538486721/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-74863059/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2368038311/10000000000) := imul_px (-74863059/312500000) (-2368038311/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1632402957/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-725948949/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (577543389/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (727602503/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (503931259587689070739/16384000000000000000) := imul_nn (62983991815460249681/2048000000000000000) (503931259587689070739/16384000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5898173/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2879/512) (1981/1048576) (by norm_num) hx9
  have hc9r : (246483567/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (494416171/625000000) := cos_encl2 _ (2879/512) (isub (246483567/312500000) (494416171/625000000) (imul_nn (7899059391/10000000000) (7899073489/10000000000) pt205.1 hd9.1 (by norm_num)) (imul_nx (-11585247/10000000000) (11585247/10000000000) pt205.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6147185223/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3058663981/5000000000) := sin_encl2 _ (2879/512) (iadd (-6147185223/10000000000) (-3058663981/5000000000) (imul_py (-1226452413/2000000000) (-76653139/125000000) pt205.2 hd9.1 (by norm_num)) (imul_px (-7461579/5000000000) (7461579/5000000000) pt205.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (246483567/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (494416171/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6147185223/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3058663981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2371845347/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2399324667/10000000000) := imul_nn (2371845347/10000000000) (2399324667/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-74578331/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-114971501/625000000) := imul_px (-74578331/400000000) (-114971501/625000000) hp9 hs9 (by norm_num)
  have hS9 : (73944239/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (947426769/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-643457443/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1111941513/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (264047794246648017681/8192000000000000000) := imul_nn (26401670934768298571/819200000000000000) (264047794246648017681/8192000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (425947/524288) (428069/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (417/512) (1061/524288) (by norm_num) hx10
  have hc10r : (6847929237/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6877382027/10000000000) := cos_encl2 _ (417/512) (isub (6847929237/10000000000) (6877382027/10000000000) (imul_nn (1372529721/2000000000) (6862662659/10000000000) pt206.1 hd10.1 (by norm_num)) (imul_px (-1839921/1250000000) (1839921/1250000000) pt206.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7259601211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3643696003/5000000000) := sin_encl2 _ (417/512) (iadd (7259601211/10000000000) (3643696003/5000000000) (imul_nn (7273489161/10000000000) (909188007/1250000000) pt206.2 hd10.1 (by norm_num)) (imul_px (-277759/200000000) (277759/200000000) pt206.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6847929237/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6877382027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7259601211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3643696003/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1943945221/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (492486893/2500000000) := imul_nn (1943945221/10000000000) (492486893/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (51520199/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (8349561/40000000) := imul_nn (51520199/250000000) (8349561/40000000) hp10 hs10 (by norm_num)
  have hS10 : (2683387611/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2917374341/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (386946537/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (975448737/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (549954882921238169787/16384000000000000000) := imul_nn (137472534937113289937/4096000000000000000) (549954882921238169787/16384000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2250467/1048576) (2255133/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (275/128) (2333/1048576) (by norm_num) hx11
  have hc11r : (-1369783197/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1088368113/2000000000) := cos_encl2 _ (275/128) (isub (-1369783197/2500000000) (-1088368113/2000000000) (imul_py (-1092098687/2000000000) (-2730239959/5000000000) pt207.1 hd11.1 (by norm_num)) (imul_px (-18639353/10000000000) (18639353/10000000000) pt207.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4182680121/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (335587173/400000000) := sin_encl2 _ (275/128) (iadd (4182680121/5000000000) (335587173/400000000) (imul_nn (1675501883/2000000000) (1047191269/1250000000) pt207.2 hd11.1 (by norm_num)) (imul_nx (-12149173/10000000000) (12149173/10000000000) pt207.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1369783197/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1088368113/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4182680121/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (335587173/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-93142609/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1466337397/10000000000) := imul_px (-93142609/625000000) (-1466337397/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (563524437/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2281927893/10000000000) := imul_nn (563524437/2500000000) (2281927893/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1193105867/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (90689809/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1513995411/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (325737663/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (569910855222432820657/16384000000000000000) := imul_nn (284921881371234430643/8192000000000000000) (569910855222432820657/16384000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1764005/524288) (1766235/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6895/2048) (1115/524288) (by norm_num) hx12
  have hc12r : (-9752450261/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871467109/5000000000) := cos_encl2 _ (6895/2048) (isub (-9752450261/10000000000) (-4871467109/5000000000) (imul_py (-4873851631/5000000000) (-9747681217/10000000000) pt208.1 hd12.1 (by norm_num)) (imul_nx (-4746999/10000000000) (4746999/10000000000) pt208.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-112641639/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2211366971/10000000000) := sin_encl2 _ (6895/2048) (iadd (-112641639/500000000) (-2211366971/10000000000) (imul_py (-174383/781250) (-2232097351/10000000000) pt208.2 hd12.1 (by norm_num)) (imul_nx (-1036519/500000000) (1036519/500000000) pt208.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9752450261/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4871467109/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-112641639/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2211366971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-632546261/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2503296161/10000000000) := imul_px (-632546261/2500000000) (-2503296161/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-73059637/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-568176519/10000000000) := imul_px (-73059637/1250000000) (-568176519/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1337079177/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1052259217/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1221756863/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2689200111/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58826857018465085807/1638400000000000000) := imul_nn (294099658275789741939/8192000000000000000) (58826857018465085807/1638400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4702327/1048576) (4707209/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9189/2048) (2441/1048576) (by norm_num) hx13
  have hc13r : (-451866823/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2213949173/10000000000) := cos_encl2 _ (9189/2048) (isub (-451866823/2000000000) (-2213949173/10000000000) (imul_py (-89465787/400000000) (-2236638613/10000000000) pt209.1 hd13.1 (by norm_num)) (imul_nx (-141809/62500000) (141809/62500000) pt209.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-609491797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1948285777/2000000000) := sin_encl2 _ (9189/2048) (iadd (-609491797/625000000) (-1948285777/2000000000) (imul_py (-1218332753/1250000000) (-9746635613/10000000000) pt209.2 hd13.1 (by norm_num)) (imul_nx (-650841/1250000000) (650841/1250000000) pt209.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-451866823/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2213949173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-609491797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1948285777/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-70154303/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-544477083/10000000000) := imul_px (-70154303/1250000000) (-544477083/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2422432523/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-598928021/2500000000) := imul_px (-2422432523/10000000000) (-598928021/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1898313601/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-15967363/100000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (21081203/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (293488027/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (75658144936266855631/2048000000000000000) := imul_nn (3782461905886344319/102400000000000000) (75658144936266855631/2048000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790419/1048576) (5795117/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5657/1024) (2349/1048576) (by norm_num) hx14
  have hc14r : (7241388459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7272232917/10000000000) := cos_encl2 _ (5657/1024) (isub (7241388459/10000000000) (7272232917/10000000000) (imul_nn (7256801583/10000000000) (7256819793/10000000000) pt210.1 hd14.1 (by norm_num)) (imul_nx (-3853281/2500000000) (3853281/2500000000) pt210.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3448279691/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858003617/1250000000) := sin_encl2 _ (5657/1024) (iadd (-3448279691/5000000000) (-858003617/1250000000) (imul_py (-860037849/1250000000) (-3440142763/5000000000) pt210.2 hd14.1 (by norm_num)) (imul_px (-1625659/1000000000) (1625659/1000000000) pt210.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7241388459/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7272232917/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3448279691/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-858003617/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1710144283/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (433806819/2500000000) := imul_nn (1710144283/10000000000) (433806819/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-65823513/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1621026121/10000000000) := imul_px (-65823513/400000000) (-1621026121/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-94084659/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (4327843/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-812253311/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-663769047/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2426127365518733591/64000000000000000) := imul_nn (310507744108472834131/8192000000000000000) (2426127365518733591/64000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (107301/524288) (109787/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (53/256) (1243/524288) (by norm_num) hx15
  have hc15r : (9781553807/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9791328073/10000000000) := cos_encl2 _ (53/256) (isub (9781553807/10000000000) (9791328073/10000000000) (imul_nn (9786427187/10000000000) (9786454693/10000000000) pt211.1 hd15.1 (by norm_num)) (imul_px (-243669/500000000) (243669/500000000) pt211.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1016173361/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1039378313/5000000000) := sin_encl2 _ (53/256) (iadd (1016173361/5000000000) (1039378313/5000000000) (imul_nn (411109757/2000000000) (2055554563/10000000000) pt211.2 hd15.1 (by norm_num)) (imul_px (-23202063/10000000000) (23202063/10000000000) pt211.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9781553807/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9791328073/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1016173361/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1039378313/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2224501457/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (112520357/500000000) := imul_nn (2224501457/10000000000) (112520357/500000000) hp15 hc15 (by norm_num)
  have hi15 : (462192237/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (119443673/2500000000) := imul_nn (462192237/10000000000) (119443673/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (2036332139/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (597224529/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-232462877/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-424881701/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (158972612714294199981/4096000000000000000) := imul_nn (158953897740313931281/4096000000000000000) (158972612714294199981/4096000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1166767/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1137/1024) (2479/1048576) (by norm_num) hx16
  have hc16r : (44222741/100000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (892929077/2000000000) := cos_encl2 _ (1137/1024) (isub (44222741/100000000) (892929077/2000000000) (imul_nn (4443453533/10000000000) (138858311/312500000) pt212.1 hd16.1 (by norm_num)) (imul_px (-21179433/10000000000) (21179433/10000000000) pt212.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019471/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484527313/5000000000) := sin_encl2 _ (1137/1024) (iadd (8948019471/10000000000) (4484527313/5000000000) (imul_nn (895852453/1000000000) (8958549567/10000000000) pt212.2 hd16.1 (by norm_num)) (imul_px (-10505059/10000000000) (10505059/10000000000) pt212.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (44222741/100000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (892929077/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019471/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4484527313/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (194165567/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (99080401/1000000000) := imul_nn (194165567/2000000000) (99080401/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (1964370859/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (248804063/1250000000) := imul_nn (1964370859/10000000000) (248804063/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1503579987/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1689851063/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (401028237/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (570334551/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (649794647246154350739/16384000000000000000) := imul_nn (81214768810680500359/2048000000000000000) (649794647246154350739/16384000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2056715/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1003/512) (2571/1048576) (by norm_num) hx17
  have hc17r : (-3807813681/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1881206483/5000000000) := cos_encl2 _ (1003/512) (isub (-3807813681/10000000000) (-1881206483/5000000000) (imul_py (-3785119013/10000000000) (-1892553817/5000000000) pt213.1 hd17.1 (by norm_num)) (imul_px (-5673667/2500000000) (5673667/2500000000) pt213.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4623327849/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2316311241/2500000000) := sin_encl2 _ (1003/512) (iadd (4623327849/5000000000) (2316311241/2500000000) (imul_nn (9255936419/10000000000) (9255964243/10000000000) pt213.2 hd17.1 (by norm_num)) (imul_nx (-9280721/10000000000) (9280721/10000000000) pt213.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3807813681/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1881206483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4623327849/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2316311241/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-25552339/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-79903253/1000000000) := imul_px (-25552339/312500000) (-79903253/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (490933529/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (397916411/2000000000) := imul_nn (490933529/2500000000) (397916411/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (1094742563/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (645167399/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (276579059/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3130251157/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (33145193615096640697/819200000000000000) := imul_nn (41426614516503034883/1024000000000000000) (33145193615096640697/819200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890127/1048576) (2895473/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2825/1024) (2673/1048576) (by norm_num) hx18
  have hc18r : (-290179141/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9266658907/10000000000) := cos_encl2 _ (2825/1024) (isub (-290179141/312500000) (-9266658907/10000000000) (imul_py (-463810539/500000000) (-9276180639/10000000000) pt214.1 hd18.1 (by norm_num)) (imul_px (-2380433/2500000000) (2380433/2500000000) pt214.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (927891813/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1879436347/5000000000) := sin_encl2 _ (2825/1024) (iadd (927891813/2500000000) (1879436347/5000000000) (imul_nn (233450869/625000000) (1867613021/5000000000) pt214.2 hd18.1 (by norm_num)) (imul_nx (-5911663/2500000000) (5911663/2500000000) pt214.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-290179141/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9266658907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (927891813/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1879436347/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1933048543/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-476854377/2500000000) := imul_px (-1933048543/10000000000) (-476854377/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (763976361/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (97812469/1250000000) := imul_nn (763976361/10000000000) (97812469/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (256436583/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (84156511/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3529766951/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3912750909/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (84413016929131168033/2048000000000000000) := imul_nn (337612317790095280839/8192000000000000000) (84413016929131168033/2048000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683711/1048576) (3689089/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (225/64) (2689/1048576) (by norm_num) hx19
  have hc19r : (-9317985821/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9299215793/10000000000) := cos_encl2 _ (225/64) (isub (-9317985821/10000000000) (-9299215793/10000000000) (imul_py (-581788507/625000000) (-4654292751/5000000000) pt215.1 hd19.1 (by norm_num)) (imul_nx (-9369709/10000000000) (9369709/10000000000) pt215.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-735518157/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226864761/625000000) := sin_encl2 _ (225/64) (iadd (-735518157/2000000000) (-226864761/625000000) (imul_py (-57089367/156250000) (-3653707473/10000000000) pt215.2 hd19.1 (by norm_num)) (imul_nx (-23871297/10000000000) (23871297/10000000000) pt215.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317985821/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9299215793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-735518157/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-226864761/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-376729031/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1858350381/10000000000) := imul_px (-376729031/2000000000) (-1858350381/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-74343063/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-725384547/10000000000) := imul_px (-74343063/1000000000) (-725384547/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-406802143/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1185098293/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2786336321/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1593683181/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (687068201207539778563/16384000000000000000) := imul_nn (343493658217866151389/8192000000000000000) (687068201207539778563/16384000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4442305/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8671/2048) (2753/1048576) (by norm_num) hx20
  have hc20r : (-925561519/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-458117997/1000000000) := cos_encl2 _ (8671/2048) (isub (-925561519/2000000000) (-458117997/1000000000) (imul_py (-2302250859/5000000000) (-4604485847/10000000000) pt216.1 hd20.1 (by norm_num)) (imul_nx (-23305877/10000000000) (23305877/10000000000) pt216.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8888944481/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1772947193/2000000000) := sin_encl2 _ (8671/2048) (iadd (-8888944481/10000000000) (-1772947193/2000000000) (imul_py (-8876855521/10000000000) (-355072997/400000000) pt216.2 hd20.1 (by norm_num)) (imul_nx (-18889/15625000) (18889/15625000) pt216.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-925561519/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-458117997/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8888944481/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1772947193/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-227455801/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-890176769/10000000000) := imul_px (-227455801/2500000000) (-890176769/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-349511849/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-430630431/2500000000) := imul_px (-349511849/2000000000) (-430630431/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-79282243/312500000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1037637531/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (259694269/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (732422319/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4364113603560219173/102400000000000000) := imul_nn (349087987231697393941/8192000000000000000) (4364113603560219173/102400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1288127/262144) (1289537/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10069/2048) (705/262144) (by norm_num) hx21
  have hc21r : (200066273/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1026670357/5000000000) := cos_encl2 _ (10069/2048) (isub (200066273/1000000000) (1026670357/5000000000) (imul_nn (253374757/1250000000) (506751347/2500000000) pt217.1 hd21.1 (by norm_num)) (imul_nx (-13167663/5000000000) (13167663/5000000000) pt217.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4898929541/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4893460483/5000000000) := sin_encl2 _ (10069/2048) (iadd (-4898929541/5000000000) (-4893460483/5000000000) (imul_py (-9792407731/10000000000) (-9792372317/10000000000) pt217.2 hd21.1 (by norm_num)) (imul_px (-5451351/10000000000) (5451351/10000000000) pt217.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (200066273/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1026670357/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4898929541/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4893460483/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (94629133/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (78626259/2000000000) := imul_nn (94629133/2500000000) (78626259/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-58621619/312500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1851642123/10000000000) := imul_px (-58621619/312500000) (-1851642123/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-539628811/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1682143767/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-209278683/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-77359497/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (708927495635482142337/16384000000000000000) := imul_nn (354422018744409745553/8192000000000000000) (708927495635482142337/16384000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917815/524288) (2920521/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11403/2048) (1353/524288) (by norm_num) hx22
  have hc22r : (3765960799/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1891449317/2500000000) := cos_encl2 _ (11403/2048) (isub (3765960799/5000000000) (1891449317/2500000000) (imul_nn (471802929/625000000) (3774436001/5000000000) pt218.1 hd22.1 (by norm_num)) (imul_nx (-8462633/5000000000) (8462633/5000000000) pt218.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-657802739/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1307808733/2000000000) := sin_encl2 _ (11403/2048) (iadd (-657802739/1000000000) (-1307808733/2000000000) (imul_py (-409909153/625000000) (-6558524607/10000000000) pt218.2 hd22.1 (by norm_num)) (imul_px (-9740471/5000000000) (9740471/5000000000) pt218.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3765960799/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1891449317/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-657802739/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1307808733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1389210641/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (141241249/1000000000) := imul_nn (1389210641/10000000000) (141241249/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1228011763/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-3015203/25000000) := imul_px (-1228011763/10000000000) (-3015203/25000000) hp22 hs22 (by norm_num)
  have hS22 : (-769304603/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-269731277/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-413025299/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-318575737/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (719122462929340349403/16384000000000000000) := imul_nn (179759451146272014083/4096000000000000000) (719122462929340349403/16384000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3243893/524288) (3246731/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (12677/2048) (1419/524288) (by norm_num) hx23
  have hc23r : (9954002877/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (497953969/500000000) := cos_encl2 _ (12677/2048) (isub (9954002877/10000000000) (497953969/500000000) (imul_nn (4978261447/5000000000) (9956559363/10000000000) pt219.1 hd23.1 (by norm_num)) (imul_nx (-2520017/10000000000) (2520017/10000000000) pt219.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-958036131/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-904137311/10000000000) := sin_encl2 _ (12677/2048) (iadd (-958036131/10000000000) (-904137311/10000000000) (imul_py (-931088427/10000000000) (-186217003/2000000000) pt219.2 hd23.1 (by norm_num)) (imul_px (-3368463/1250000000) (3368463/1250000000) pt219.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9954002877/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (497953969/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-958036131/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-904137311/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1791853489/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (226857897/1250000000) := imul_nn (1791853489/10000000000) (226857897/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-87292431/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-162756793/10000000000) := imul_px (-87292431/5000000000) (-162756793/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (511274443/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1545131899/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2239711357/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-877817739/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (728883467936676793207/16384000000000000000) := imul_nn (364398830241417481661/8192000000000000000) (728883467936676793207/16384000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (523925/1048576) (529771/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1029/2048) (2923/1048576) (by norm_num) hx24
  have hc24r : (1750127319/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1097189857/1250000000) := cos_encl2 _ (1029/2048) (isub (1750127319/2000000000) (1097189857/1250000000) (imul_nn (8764060699/10000000000) (273877961/312500000) pt220.1 hd24.1 (by norm_num)) (imul_px (-1678013/1250000000) (1678013/1250000000) pt220.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4791217017/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840097137/10000000000) := sin_encl2 _ (1029/2048) (iadd (4791217017/10000000000) (4840097137/10000000000) (imul_nn (4815647721/10000000000) (4815666433/10000000000) pt220.2 hd24.1 (by norm_num)) (imul_px (-1526919/625000000) (1526919/625000000) pt220.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1750127319/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1097189857/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4791217017/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4840097137/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1538991681/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (48843923/312500000) := imul_nn (1538991681/10000000000) (48843923/312500000) hp24 hc24 (by norm_num)
  have hi24 : (842640767/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (861872101/10000000000) := imul_nn (842640767/10000000000) (861872101/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2561540567/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (621627487/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-139707059/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-893763377/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (738245951557902986551/16384000000000000000) := imul_nn (46134940119388055027/1024000000000000000) (738245951557902986551/16384000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (17553/16384) (17647/16384) hx25r (by norm_num)
  have hd25 := dtrig _ (275/256) (47/16384) (by norm_num) hx25
  have hc25r : (236947573/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197353623/2500000000) := cos_encl2 _ (275/256) (isub (236947573/500000000) (1197353623/2500000000) (imul_nn (2382086587/5000000000) (2382096389/5000000000) pt221.1 hd25.1 (by norm_num)) (imul_px (-12610857/5000000000) (12610857/5000000000) pt221.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2194619793/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (550365561/625000000) := sin_encl2 _ (275/256) (iadd (2194619793/2500000000) (550365561/625000000) (imul_nn (1758429197/2000000000) (8792182163/10000000000) pt221.2 hd25.1 (by norm_num)) (imul_px (-13666813/10000000000) (13666813/10000000000) pt221.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (236947573/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197353623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2194619793/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (550365561/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (407524241/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (834151851/10000000000) := imul_nn (407524241/5000000000) (834151851/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1509803631/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (766838539/5000000000) := imul_nn (1509803631/10000000000) (766838539/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3376589049/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1971144643/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (112733041/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (639913701/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2860447/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (747241182898895059969/16384000000000000000) := imul_nn (373576607145972792957/8192000000000000000) (747241182898895059969/16384000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1699019/1048576) (1704757/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (831/512) (2869/1048576) (by norm_num) hx26
  have hc26r : (-549591341/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-494942233/10000000000) := cos_encl2 _ (831/512) (isub (-549591341/10000000000) (-494942233/10000000000) (imul_py (-104453553/2000000000) (-522265809/10000000000) pt222.1 hd26.1 (by norm_num)) (imul_px (-3415447/1250000000) (3415447/1250000000) pt222.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9984886153/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (249694537/250000000) := sin_encl2 _ (831/512) (iadd (9984886153/10000000000) (249694537/250000000) (imul_nn (4993157563/5000000000) (9986352507/10000000000) pt222.2 hd26.1 (by norm_num)) (imul_nx (-1428973/10000000000) (1428973/10000000000) pt222.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-549591341/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-494942233/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9984886153/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (249694537/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-46851543/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-83318323/10000000000) := imul_px (-46851543/5000000000) (-83318323/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1680850651/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (851438033/5000000000) := imul_nn (1680850651/10000000000) (851438033/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3282885963/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3858970963/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (448395923/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2342789767/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (700607/4194304) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (755896889381433265921/16384000000000000000) := imul_nn (47237993861601751603/1024000000000000000) (755896889381433265921/16384000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252919/1048576) (2258825/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2203/1024) (2953/1048576) (by norm_num) hx27
  have hc27r : (-2754280581/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-546144411/1000000000) := cos_encl2 _ (2203/1024) (isub (-2754280581/5000000000) (-546144411/1000000000) (imul_py (-685626689/1250000000) (-68562397/125000000) pt223.1 hd27.1 (by norm_num)) (imul_px (-470953/200000000) (470953/200000000) pt223.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (2086504157/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8376943581/10000000000) := sin_encl2 _ (2203/1024) (iadd (2086504157/2500000000) (8376943581/10000000000) (imul_nn (334458541/400000000) (2090374171/2500000000) pt223.2 hd27.1 (by norm_num)) (imul_nx (-15446897/10000000000) (15446897/10000000000) pt223.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-2754280581/5000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-546144411/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (2086504157/2500000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8376943581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-920137527/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-450298033/5000000000) := imul_px (-920137527/10000000000) (-450298033/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (172033019/1250000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (699632801/5000000000) := imul_nn (172033019/1250000000) (699632801/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (590687109/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (2958374897/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (792461961/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3742055369/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-676034889/5000000000) (-214124077/2000000000) hM hS27 (by norm_num)
  have e2 := imul_nn (44367422319/10000000000) (52382608449/10000000000) hT hI27 (by norm_num)
  have e3 := icmul (-24843713229/10000000000) (-12158046891/5000000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (1135727457/625000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (13497947141/5000000000) := iadd (1135727457/625000000) (13497947141/5000000000) (iadd (43015352541/10000000000) (1603499627/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1322827629/400000000) (41412373307/10000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-1710236243/10000000000) (-179542163/1250000000) hM hI27 (by norm_num)
  have f3 := icmul (4644891513/1250000000) (18890085627/5000000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-130925729/400000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (2981738723/5000000000) := isub (-130925729/400000000) (2981738723/5000000000) (isub (34507028029/10000000000) (862452191/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (12752581/312500000) (84106321/2000000000) hM hr27 (by norm_num)
  have u2 := imul_nn (19263162101/10000000000) (1958741251/1000000000) hT hi27 (by norm_num)
  have hY := iadd (19671244693/10000000000) (4001588823/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12880409039/10000000000) (-252107533/200000000) hT hr27 (by norm_num)
  have v2 := imul_py (-159877027/2500000000) (-623619693/10000000000) hM hi27 (by norm_num)
  have hYI := isub (-6128394673/5000000000) (-5982934271/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-981018995513/5000000000) (-980768792107/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12028417587/10000000000) (1640431881/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (35331060633/2000000000) (36106895699/2000000000) hw hr27 (by norm_num)
  have g2 := imul_nn (1655427993/10000000000) (1836319923/10000000000) hwi hi27 (by norm_num)
  have hZ := iadd (89155365579/5000000000) (91185399209/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-301884587/2500000000) (-216654911/2000000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-137270613533/5000000000) (-53991877199/2000000000) hw hi27 (by norm_num)
  have hZI := isub (268751847647/10000000000) (273457952511/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1089751127/1250000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (17723144771/10000000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3539272057/10000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (6467939073/5000000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1089751127/1250000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3539272057/10000000000)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 27 σ t (139/256) (35/64) (229349/16384) (700607/4194304) (1089751127/1250000000) (3539272057/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (139/256) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (229349/16384) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (229349/16384) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-117/256) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2878791/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (79486306357014650943/8192000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (79486306357014650943/8192000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3585849/1048576) (3587271/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (7005/2048) (711/1048576) (by norm_num) hx2
  have hc2r : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9611947193/10000000000) := cos_encl2 _ (7005/2048) (isub (-9615681719/10000000000) (-9611947193/10000000000) (imul_py (-4806907781/5000000000) (-192276267/200000000) pt225.1 hd2.1 (by norm_num)) (imul_nx (-1866157/10000000000) (1866157/10000000000) pt225.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-27456707/100000000) := sin_encl2 _ (7005/2048) (iadd (-275870887/1000000000) (-27456707/100000000) (imul_py (-1376095051/5000000000) (-688047367/2500000000) pt225.2 hd2.1 (by norm_num)) (imul_nx (-407423/625000000) (407423/625000000) pt225.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9615681719/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9611947193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-275870887/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-27456707/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1649948239/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1644846991/2500000000) := imul_px (-1649948239/2500000000) (-1644846991/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1893459861/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-939707241/5000000000) := imul_px (-1893459861/10000000000) (-939707241/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (850051761/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (855153009/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1893459861/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-939707241/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9239705/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (125982814896764303561/8192000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (125982814896764303561/8192000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (737251/262144) (737821/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2881/1024) (285/262144) (by norm_num) hx3
  have hc3r : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463002147/10000000000) := cos_encl2 _ (2881/1024) (isub (-9470014897/10000000000) (-9463002147/10000000000) (imul_py (-236662783/250000000) (-2366626431/2500000000) pt226.1 hd3.1 (by norm_num)) (imul_px (-3503577/10000000000) (3503577/10000000000) pt226.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1616446927/5000000000) := sin_encl2 _ (2881/1024) (iadd (1606154089/5000000000) (1616446927/5000000000) (imul_nn (3222600063/10000000000) (3222601969/10000000000) pt226.2 hd3.1 (by norm_num)) (imul_nx (-2058377/2000000000) (2058377/2000000000) pt226.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9470014897/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9463002147/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1606154089/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1616446927/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5215415001/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2594616363/5000000000) := imul_px (-5215415001/10000000000) (-2594616363/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1761535553/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1780449481/10000000000) := imul_nn (1761535553/10000000000) (1780449481/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1815207957/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-176862069/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-32981077/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-98965001/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7903515/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (158972612714135949171/8192000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (158972612714135949171/8192000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (145825/262144) (146527/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (571/1024) (351/262144) (by norm_num) hx4
  have hc4r : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (849226953/1000000000) := cos_encl2 _ (571/1024) (isub (264940353/312500000) (849226953/1000000000) (imul_nn (8485176609/10000000000) (8485184217/10000000000) pt227.1 hd4.1 (by norm_num)) (imul_px (-7085313/10000000000) (7085313/10000000000) pt227.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (530301973/1000000000) := sin_encl2 _ (571/1024) (iadd (5280292361/10000000000) (530301973/1000000000) (imul_nn (5291653673/10000000000) (2645829209/5000000000) pt227.2 hd4.1 (by norm_num)) (imul_px (-355041/312500000) (355041/312500000) pt227.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (264940353/312500000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (849226953/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5280292361/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (530301973/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3972339659/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4000591017/10000000000) := imul_nn (3972339659/10000000000) (4000591017/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2474037377/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (499635887/2000000000) := imul_nn (2474037377/10000000000) (499635887/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1078565851/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2231970327/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2342113069/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1199607217/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7001663/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (369122975778634418283/16384000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (369122975778634418283/16384000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (482309/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (7539/2048) (187/131072) (by norm_num) hx5
  have hc5r : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2143002817/2500000000) := cos_encl2 _ (7539/2048) (isub (-8586679547/10000000000) (-2143002817/2500000000) (imul_py (-4289674887/5000000000) (-8579341041/10000000000) pt228.1 hd5.1 (by norm_num)) (imul_nx (-7329773/10000000000) (7329773/10000000000) pt228.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2562668741/5000000000) := sin_encl2 _ (7539/2048) (iadd (-2574911487/5000000000) (-2562668741/5000000000) (imul_py (-5137582843/10000000000) (-5137577613/10000000000) pt228.2 hd5.1 (by norm_num)) (imul_nx (-12240131/10000000000) (12240131/10000000000) pt228.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8586679547/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2143002817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2574911487/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2562668741/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3583493023/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3554948737/10000000000) := imul_px (-3583493023/10000000000) (-3554948737/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2149184047/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2125558569/10000000000) := imul_px (-2149184047/10000000000) (-2125558569/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1426361321/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-132297841/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (96464511/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (54731173/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6341737/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (410938242507770974229/16384000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (410938242507770974229/16384000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1633607/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (6383/1024) (441/262144) (by norm_num) hx6
  have hc6r : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497111527/2500000000) := cos_encl2 _ (6383/1024) (isub (4993378777/5000000000) (2497111527/2500000000) (imul_nn (2496898691/2500000000) (4993804449/5000000000) pt229.1 hd6.1 (by norm_num)) (imul_nx (-83721/1000000000) (83721/1000000000) pt229.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240430183/5000000000) := sin_encl2 _ (6383/1024) (iadd (-128616253/2500000000) (-240430183/5000000000) (imul_py (-248831521/5000000000) (-3887987/78125000) pt229.2 hd6.1 (by norm_num)) (imul_px (-1680197/1000000000) (1680197/1000000000) pt229.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4993378777/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2497111527/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-128616253/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-240430183/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (937158103/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (943900619/2500000000) := imul_nn (937158103/2500000000) (943900619/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-97233111/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-22561987/1250000000) := imul_px (-97233111/5000000000) (-22561987/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2322271091/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1226312033/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-3843/25000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (93159969/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5832547/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (446292546775472769271/16384000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (446292546775472769271/16384000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1104565/524288) (1106251/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2159/1024) (843/524288) (by norm_num) hx7
  have hc7r : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-638370099/1250000000) := cos_encl2 _ (2159/1024) (isub (-5134589089/10000000000) (-638370099/1250000000) (imul_py (-5120778251/10000000000) (-512077163/1000000000) pt230.1 hd7.1 (by norm_num)) (imul_px (-6905419/5000000000) (6905419/5000000000) pt230.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (859762423/1000000000) := sin_encl2 _ (2159/1024) (iadd (8581145777/10000000000) (859762423/1000000000) (imul_nn (8589379451/10000000000) (2147347639/2500000000) pt230.2 hd7.1 (by norm_num)) (imul_nx (-4116837/5000000000) (4116837/5000000000) pt230.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5134589089/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-638370099/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8581145777/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (859762423/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1785023939/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1761973457/10000000000) := imul_px (-1785023939/10000000000) (-1761973457/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1480308123/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2988937343/10000000000) := imul_nn (1480308123/5000000000) (2988937343/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (33577947/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (690650609/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1479539523/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (96315541/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2712317/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (476917838142514265449/16384000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (476917838142514265449/16384000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (260547/65536) (260797/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (4073/1024) (125/65536) (by norm_num) hx8
  have hc8r : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-669059471/1000000000) := cos_encl2 _ (4073/1024) (isub (-1343781869/2000000000) (-669059471/1000000000) (imul_py (-3352379063/5000000000) (-6704745929/10000000000) pt231.1 hd8.1 (by norm_num)) (imul_nx (-14151219/10000000000) (14151219/10000000000) pt231.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7406512073/10000000000) := sin_encl2 _ (4073/1024) (iadd (-3716051097/5000000000) (-7406512073/10000000000) (imul_py (-3709656941/5000000000) (-1483860077/2000000000) pt231.2 hd8.1 (by norm_num)) (imul_nx (-1598539/1250000000) (1598539/1250000000) pt231.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1343781869/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-669059471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3716051097/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7406512073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1086223843/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2145789703/10000000000) := imul_px (-1086223843/5000000000) (-2145789703/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2403046743/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2375396811/10000000000) := imul_px (-2403046743/10000000000) (-2375396811/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-817600267/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-727569547/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (556032303/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (706700501/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (79509/262144) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (125982814896817512529/4096000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (125982814896817512529/4096000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2948869/524288) (2950907/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11523/2048) (1019/524288) (by norm_num) hx9
  have hc9r : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7931853237/10000000000) := cos_encl2 _ (11523/2048) (isub (3954053089/5000000000) (7931853237/10000000000) (imul_nn (7919972227/10000000000) (1979996797/2500000000) pt232.1 hd9.1 (by norm_num)) (imul_nx (-11866049/10000000000) (11866049/10000000000) pt232.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6089822783/10000000000) := sin_encl2 _ (11523/2048) (iadd (-3060310353/5000000000) (-6089822783/10000000000) (imul_py (-6105227511/10000000000) (-3052607989/5000000000) pt232.2 hd9.1 (by norm_num)) (imul_px (-3078639/2000000000) (3078639/2000000000) pt232.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3954053089/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7931853237/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3060310353/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6089822783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1189024807/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1202876509/5000000000) := imul_nn (1189024807/5000000000) (1202876509/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1856401183/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1831272923/10000000000) := imul_px (-1856401183/10000000000) (-1831272923/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (18571227/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (237653481/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-16254611/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-562286211/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2402821/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (52809558849287678539/1638400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (52809558849287678539/1638400000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (856107/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (419/512) (2005/1048576) (by norm_num) hx10
  have hc10r : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (856019649/1250000000) := cos_encl2 _ (419/512) (isub (6820226809/10000000000) (856019649/1250000000) (imul_nn (6834185753/10000000000) (854274781/1250000000) pt233.1 hd10.1 (by norm_num)) (imul_px (-436217/312500000) (436217/312500000) pt233.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3656661779/5000000000) := sin_encl2 _ (419/512) (iadd (7287174637/10000000000) (3656661779/5000000000) (imul_nn (912530303/1250000000) (7300255771/10000000000) pt233.2 hd10.1 (by norm_num)) (imul_px (-13067787/10000000000) (13067787/10000000000) pt233.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226809/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (856019649/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7287174637/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3656661779/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1936081237/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (490394113/2500000000) := imul_nn (1936081237/10000000000) (490394113/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (2068635323/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2094818047/10000000000) := imul_nn (2068635323/10000000000) (2094818047/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2678930317/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (364023797/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (768266443/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1552393/16000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4563273/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (274977441460409345233/8192000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (274977441460409345233/8192000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1127561/524288) (1129847/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4409/2048) (1143/524288) (by norm_num) hx11
  have hc11r : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1095806297/2000000000) := cos_encl2 _ (4409/2048) (isub (-1378866817/2500000000) (-1095806297/2000000000) (imul_py (-5497255909/10000000000) (-1374310711/2500000000) pt234.1 hd11.1 (by norm_num)) (imul_px (-18211359/10000000000) (18211359/10000000000) pt234.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8365437593/10000000000) := sin_encl2 _ (4409/2048) (iadd (834144861/1000000000) (8365437593/10000000000) (imul_nn (334137327/400000000) (2088363257/2500000000) pt234.2 hd11.1 (by norm_num)) (imul_nx (-2396913/2000000000) (2396913/2000000000) pt234.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1378866817/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1095806297/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (834144861/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8365437593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-750082221/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1476358719/10000000000) := imul_px (-750082221/5000000000) (-1476358719/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (561913653/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2275334329/10000000000) := imul_nn (561913653/2500000000) (2275334329/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (9430127/80000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1435831657/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (603184211/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1622789977/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4352697/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (569910855222013111987/16384000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (569910855222013111987/16384000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3532063/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6903/2048) (2273/1048576) (by norm_num) hx12
  have hc12r : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9733965847/10000000000) := cos_encl2 _ (6903/2048) (isub (-24359577/25000000) (-9733965847/10000000000) (imul_py (-1947781953/2000000000) (-4869443441/5000000000) pt235.1 hd12.1 (by norm_num)) (imul_nx (-984207/2000000000) (984207/2000000000) pt235.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2249045853/10000000000) := sin_encl2 _ (6903/2048) (iadd (-572818323/2500000000) (-2249045853/10000000000) (imul_py (-7094257/31250000) (-454031381/2000000000) pt235.2 hd12.1 (by norm_num)) (imul_nx (-5277763/2500000000) (5277763/2500000000) pt235.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-24359577/25000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9733965847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-572818323/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2249045853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2527948803/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2500991877/10000000000) := imul_px (-2527948803/10000000000) (-2500991877/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-29722507/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-144464381/2500000000) := imul_px (-29722507/500000000) (-144464381/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-84323933/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-53258011/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (484294183/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (266772243/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2083789/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (588268570184230920051/16384000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (588268570184230920051/16384000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4707111/1048576) (4711641/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4599/1024) (2265/1048576) (by norm_num) hx13
  have hc13r : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086355781/5000000000) := cos_encl2 _ (4599/1024) (isub (-34607277/156250000) (-1086355781/5000000000) (imul_py (-438758241/2000000000) (-438757217/2000000000) pt236.1 hd13.1 (by norm_num)) (imul_nx (-21074523/10000000000) (21074523/10000000000) pt236.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9751635373/10000000000) := sin_encl2 _ (4599/1024) (iadd (-610070977/625000000) (-9751635373/10000000000) (imul_py (-2439099221/2500000000) (-9756374121/10000000000) pt236.2 hd13.1 (by norm_num)) (imul_nx (-1184687/2500000000) (1184687/2500000000) pt236.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-34607277/156250000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1086355781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-610070977/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9751635373/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-110037633/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-534335507/10000000000) := imul_px (-110037633/2000000000) (-534335507/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2424734481/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-299777771/1250000000) := imul_px (-2424734481/10000000000) (-299777771/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1899371093/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1599495727/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1631783/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (134750131/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4003211/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (7565814493621433471/204800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (7565814493621433471/204800000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5794979/1048576) (5799773/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11323/2048) (2397/1048576) (by norm_num) hx14
  have hc14r : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3651320179/5000000000) := cos_encl2 _ (11323/2048) (isub (7271311261/10000000000) (3651320179/5000000000) (imul_nn (7286966289/10000000000) (728698533/1000000000) pt237.1 hd14.1 (by norm_num)) (imul_nx (-3913757/2500000000) (3913757/2500000000) pt237.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1366334101/2000000000) := sin_encl2 _ (11323/2048) (iadd (-1716250969/2500000000) (-1366334101/2000000000) (imul_py (-3424173069/5000000000) (-6848328243/10000000000) pt237.2 hd14.1 (by norm_num)) (imul_px (-8328869/5000000000) (8328869/5000000000) pt237.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7271311261/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3651320179/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1716250969/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1366334101/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1717210927/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (871241397/5000000000) := imul_nn (1717210927/10000000000) (871241397/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1638058367/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-806692137/5000000000) := imul_px (-1638058367/10000000000) (-806692137/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-91080083/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (142987067/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1641321933/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-335971003/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3856021/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (621088605572375402579/16384000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (621088605572375402579/16384000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (109641/524288) (112055/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (433/2048) (1207/524288) (by norm_num) hx15
  have hc15r : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (391286329/400000000) := cos_encl2 _ (433/2048) (isub (2443117479/2500000000) (391286329/400000000) (imul_nn (1955460223/2000000000) (4888663513/5000000000) pt238.1 hd15.1 (by norm_num)) (imul_px (-4831199/10000000000) (4831199/10000000000) pt238.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (84842021/400000000) := sin_encl2 _ (433/2048) (iadd (1038013413/5000000000) (84842021/400000000) (imul_nn (1049267947/5000000000) (2098541457/10000000000) pt238.2 hd15.1 (by norm_num)) (imul_px (-5627267/2500000000) (5627267/2500000000) pt238.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2443117479/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (391286329/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1038013413/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (84842021/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (69451113/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (562074893/2500000000) := imul_nn (69451113/312500000) (562074893/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (11803147/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (97499077/2000000000) := imul_nn (11803147/250000000) (97499077/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (40805509/200000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2391286639/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1169196053/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-856388627/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3723237/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (317945225428378086929/8192000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (317945225428378086929/8192000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1166387/1048576) (1171405/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2283/2048) (2509/1048576) (by norm_num) hx16
  have hc16r : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2212768401/5000000000) := cos_encl2 _ (2283/2048) (isub (4382559683/10000000000) (2212768401/5000000000) (imul_nn (2202020969/5000000000) (4404054547/10000000000) pt239.1 hd16.1 (by norm_num)) (imul_px (-4296451/2000000000) (4296451/2000000000) pt239.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2247131959/2500000000) := sin_encl2 _ (2283/2048) (iadd (8967426363/10000000000) (2247131959/2500000000) (imul_nn (1122245531/1250000000) (8977989951/10000000000) pt239.2 hd16.1 (by norm_num)) (imul_px (-2107577/2000000000) (2107577/2000000000) pt239.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4382559683/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2212768401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8967426363/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2247131959/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (38484371/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (982124947/10000000000) := imul_nn (38484371/400000000) (982124947/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (24607891/125000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (997377021/5000000000) := imul_nn (24607891/125000000) (997377021/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (120095389/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1686705793/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (799435227/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (227673083/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3602673/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (162448661811433373831/4096000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (162448661811433373831/4096000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1028063/524288) (1030689/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (4021/2048) (1313/524288) (by norm_num) hx17
  have hc17r : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3802607677/10000000000) := cos_encl2 _ (4021/2048) (isub (-48111203/125000000) (-3802607677/10000000000) (imul_py (-1912878979/5000000000) (-3825745959/10000000000) pt240.1 hd17.1 (by norm_num)) (imul_px (-11569141/5000000000) (11569141/5000000000) pt240.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9248822131/10000000000) := sin_encl2 _ (4021/2048) (iadd (922963109/1000000000) (9248822131/10000000000) (imul_nn (9239212123/10000000000) (4619620549/5000000000) pt240.2 hd17.1 (by norm_num)) (imul_nx (-9581033/10000000000) (9581033/10000000000) pt240.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-48111203/125000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3802607677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (922963109/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9248822131/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-413248377/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-100946097/1250000000) := imul_px (-413248377/5000000000) (-100946097/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (12250741/62500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (49651387/250000000) := imul_nn (12250741/62500000) (49651387/250000000) hp17 hs17 (by norm_num)
  have hS17 : (2175887971/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (256584281/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2759553787/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (624884179/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3492581/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (82862984037688966147/2048000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (82862984037688966147/2048000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2895373/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1415/512) (2547/1048576) (by norm_num) hx18
  have hc18r : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642674173/5000000000) := cos_encl2 _ (1415/512) (isub (-1162912663/1250000000) (-4642674173/5000000000) (imul_py (-1858867707/2000000000) (-1858862223/2000000000) pt241.1 hd18.1 (by norm_num)) (imul_px (-8962769/10000000000) (8962769/10000000000) pt241.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (148498549/400000000) := sin_encl2 _ (1415/512) (iadd (1833650391/5000000000) (148498549/400000000) (imul_nn (368987681/1000000000) (3689887697/10000000000) pt241.2 hd18.1 (by norm_num)) (imul_nx (-5644007/2500000000) (5644007/2500000000) pt241.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1162912663/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4642674173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650391/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (148498549/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-193670591/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-955632239/5000000000) := imul_px (-193670591/1000000000) (-955632239/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (377432351/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (772838609/10000000000) := imul_nn (377432351/5000000000) (772838609/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (239182061/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (163644583/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3514418489/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (243578719/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (847885/4194304) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (675304135432628030151/16384000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (675304135432628030151/16384000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3688863/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3605/1024) (2657/1048576) (by norm_num) hx19
  have hc19r : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9281261693/10000000000) := cos_encl2 _ (3605/1024) (isub (-9300038057/10000000000) (-9281261693/10000000000) (imul_py (-9290664789/10000000000) (-9290634961/10000000000) pt242.1 hd19.1 (by norm_num)) (imul_nx (-2343317/2500000000) (2343317/2500000000) pt242.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3675574367/10000000000) := sin_encl2 _ (3605/1024) (iadd (-232666857/625000000) (-3675574367/10000000000) (imul_py (-1849563989/5000000000) (-3699116101/10000000000) pt242.2 hd19.1 (by norm_num)) (imul_nx (-11770867/5000000000) (11770867/5000000000) pt242.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9300038057/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9281261693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-232666857/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3675574367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1880016987/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1854762443/10000000000) := imul_px (-1880016987/10000000000) (-1854762443/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-188135851/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-734524843/10000000000) := imul_px (-188135851/2500000000) (-734524843/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-820417463/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1200184111/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (552375017/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3162734661/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3298387/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (687068201207118235101/16384000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (687068201207118235101/16384000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (555247/131072) (555921/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (8681/2048) (337/131072) (by norm_num) hx20
  have hc20r : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4538207033/10000000000) := cos_encl2 _ (8681/2048) (isub (-91679677/200000000) (-4538207033/10000000000) (imul_py (-228055149/500000000) (-4561087903/10000000000) pt243.1 hd20.1 (by norm_num)) (imul_nx (-2288087/1000000000) (2288087/1000000000) pt243.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4443738017/5000000000) := sin_encl2 _ (8681/2048) (iadd (-891095961/1000000000) (-4443738017/5000000000) (imul_py (-889923253/1000000000) (-4449601557/5000000000) pt243.2 hd20.1 (by norm_num)) (imul_nx (-293177/250000000) (293177/250000000) pt243.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-91679677/200000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4538207033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-891095961/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4443738017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-225301873/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-7054613/80000000) := imul_px (-225301873/2500000000) (-7054613/80000000) hp20 hc20 (by norm_num)
  have hi20 : (-875943701/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-53966887/312500000) := imul_px (-875943701/5000000000) (-53966887/312500000) hp20 hs20 (by norm_num)
  have hS20 : (-1271021209/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-130125671/625000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1009987683/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1435794277/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3212155/16777216) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (698258176569213294869/16384000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (698258176569213294869/16384000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5158135/1048576) (5163785/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (315/64) (2825/1048576) (by norm_num) hx21
  have hc21r : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131620259/625000000) := cos_encl2 _ (315/64) (isub (2053211981/10000000000) (131620259/625000000) (imul_nn (4061649/19531250) (2079571837/10000000000) pt244.1 hd21.1 (by norm_num)) (imul_nx (-26352307/10000000000) (26352307/10000000000) pt244.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4887870581/5000000000) := sin_encl2 _ (315/64) (iadd (-611686371/625000000) (-4887870581/5000000000) (imul_py (-9781379299/10000000000) (-9781343799/10000000000) pt244.2 hd21.1 (by norm_num)) (imul_px (-5602637/10000000000) (5602637/10000000000) pt244.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (2053211981/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131620259/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-611686371/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4887870581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (388458617/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (80639777/2000000000) := imul_nn (388458617/10000000000) (80639777/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-468452319/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1849526953/10000000000) := imul_px (-468452319/2500000000) (-1849526953/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2153583801/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1678811851/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-863821593/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-103433169/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (783009/4194304) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (708927495635060140177/16384000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (708927495635060140177/16384000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2920293/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11413/2048) (1435/524288) (by norm_num) hx22
  have hc22r : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598655977/10000000000) := cos_encl2 _ (11413/2048) (isub (3781463851/5000000000) (7598655977/10000000000) (imul_nn (7580777641/10000000000) (3790403019/5000000000) pt245.1 hd22.1 (by norm_num)) (imul_nx (-17849939/10000000000) (17849939/10000000000) pt245.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1625208811/2500000000) := sin_encl2 _ (11413/2048) (iadd (-3271178847/5000000000) (-1625208811/2500000000) (imul_py (-1630402171/2500000000) (-3260792127/5000000000) pt245.2 hd22.1 (by norm_num)) (imul_px (-2074901/1000000000) (2074901/1000000000) pt245.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3781463851/5000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598655977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3271178847/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1625208811/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (697464751/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1418546681/10000000000) := imul_nn (697464751/5000000000) (1418546681/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-610676403/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-599516961/5000000000) := imul_px (-610676403/5000000000) (-599516961/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-758654299/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-26026517/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2085174399/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-806383299/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1528673/8388608) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (359561231464459058947/8192000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (359561231464459058947/8192000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6493449/1048576) (6499063/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (793/128) (2807/1048576) (by norm_num) hx23
  have hc23r : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311367687/312500000) := cos_encl2 _ (793/128) (isub (4979515847/5000000000) (311367687/312500000) (imul_nn (77823289/78125000) (4980708343/5000000000) pt246.1 hd23.1 (by norm_num)) (imul_nx (-1174649/5000000000) (1174649/5000000000) pt246.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-425464071/5000000000) := sin_encl2 _ (793/128) (iadd (-113032999/1250000000) (-425464071/5000000000) (imul_py (-21939941/250000000) (-438797247/5000000000) pt246.2 hd23.1 (by norm_num)) (imul_px (-1666647/625000000) (1666647/625000000) pt246.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4979515847/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (311367687/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-113032999/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-425464071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1792758743/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (72628689/400000000) := imul_nn (1792758743/10000000000) (72628689/400000000) hp23 hc23 (by norm_num)
  have hi23 : (-2574779/156250000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-2393413/156250000) := imul_px (-2574779/156250000) (-2393413/156250000) hp23 hs23 (by norm_num)
  have hS23 : (258526111/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (311090411/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-449992051/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-176594503/1000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2987505/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (728883467936254332349/16384000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (728883467936254332349/16384000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (529697/1048576) (535263/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (65/128) (2783/1048576) (by norm_num) hx24
  have hc24r : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4375504479/5000000000) := cos_encl2 _ (65/128) (isub (4362583197/5000000000) (4375504479/5000000000) (imul_nn (8738072287/10000000000) (1747620613/2000000000) pt247.1 hd24.1 (by norm_num)) (imul_px (-12905893/10000000000) (12905893/10000000000) pt247.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (977172221/2000000000) := sin_encl2 _ (65/128) (iadd (4839460803/10000000000) (977172221/2000000000) (imul_nn (486265239/1000000000) (2431334759/5000000000) pt247.2 hd24.1 (by norm_num)) (imul_px (-23191587/10000000000) (23191587/10000000000) pt247.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4362583197/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4375504479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4839460803/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (977172221/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1534512187/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (77914247/500000000) := imul_nn (1534512187/10000000000) (77914247/500000000) hp24 hc24 (by norm_num)
  have hi24 : (106390687/1250000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (870021253/10000000000) := imul_nn (106390687/1250000000) (870021253/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2568616631/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (622747399/2000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1398834759/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-895923777/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (721375/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (91313/524288) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (92280743944685037043/2048000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (92280743944685037043/2048000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (282127/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (1105/1024) (753/262144) (by norm_num) hx25
  have hc25r : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4746527353/10000000000) := cos_encl2 _ (1105/1024) (isub (2347932163/5000000000) (4746527353/10000000000) (imul_nn (47211861/100000000) (4721205579/10000000000) pt248.1 hd25.1 (by norm_num)) (imul_px (-12660887/5000000000) (12660887/5000000000) pt248.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2207225357/2500000000) := sin_encl2 _ (1105/1024) (iadd (8801742043/10000000000) (2207225357/2500000000) (imul_nn (8815303551/10000000000) (110191749/125000000) pt248.2 hd25.1 (by norm_num)) (imul_px (-3390377/2500000000) (3390377/2500000000) pt248.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (2347932163/5000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4746527353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8801742043/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (2207225357/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (20190949/250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (413341191/5000000000) := imul_nn (20190949/250000000) (413341191/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (756902297/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (61507681/400000000) := imul_nn (756902297/5000000000) (61507681/400000000) hp25 hs25 (by norm_num)
  have hS25 : (3376254591/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3940419377/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (22993967/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (80221031/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (706067/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2860447/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (747241182898472140413/16384000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (747241182898472140413/16384000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1704649/1048576) (1710391/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3335/2048) (2871/1048576) (by norm_num) hx26
  have hc26r : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548560901/10000000000) := cos_encl2 _ (3335/2048) (isub (-603232157/10000000000) (-548560901/10000000000) (imul_py (-575897609/10000000000) (-575895449/10000000000) pt249.1 hd26.1 (by norm_num)) (imul_px (-6833637/2500000000) (6833637/2500000000) pt249.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9984980133/10000000000) := sin_encl2 _ (3335/2048) (iadd (1996357819/2000000000) (9984980133/10000000000) (imul_nn (9983365903/10000000000) (399336133/400000000) pt249.2 hd26.1 (by norm_num)) (imul_nx (-197101/1250000000) (197101/1250000000) pt249.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-603232157/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-548560901/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (1996357819/2000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9984980133/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-102848627/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-46172231/5000000000) := imul_px (-102848627/10000000000) (-46172231/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (840164647/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (106399903/625000000) := imul_nn (840164647/5000000000) (106399903/625000000) hp26 hs26 (by norm_num)
  have hS26 : (818351491/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (769614983/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1795299129/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (293020837/1250000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2766575/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (700607/4194304) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (94487111172626264627/2048000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (94487111172626264627/2048000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1129307/524288) (1132197/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4417/2048) (1445/524288) (by norm_num) hx27
  have hc27r : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5506859807/10000000000) := cos_encl2 _ (4417/2048) (isub (-5552808311/10000000000) (-5506859807/10000000000) (imul_py (-5529844561/10000000000) (-5529823557/10000000000) pt250.1 hd27.1 (by norm_num)) (imul_px (-18371/8000000) (18371/8000000) pt250.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2086789151/2500000000) := sin_encl2 _ (4417/2048) (iadd (8316643139/10000000000) (2086789151/2500000000) (imul_nn (520742753/625000000) (1666383139/2000000000) pt250.2 hd27.1 (by norm_num)) (imul_nx (-15240909/10000000000) (15240909/10000000000) pt250.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5552808311/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5506859807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8316643139/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (2086789151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-927528471/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-908085147/10000000000) := imul_px (-927528471/10000000000) (-908085147/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (685710221/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (697145027/5000000000) := imul_nn (685710221/5000000000) (697145027/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (2345877493/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (367498721/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3166719571/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (14953827/40000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2712095/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2747633/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (382118886101977949021/8192000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (382118886101977949021/8192000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2792431/1048576) (2798609/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (1365/512) (3089/1048576) (by norm_num) hx28
  have hc28r : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8876760337/10000000000) := cos_encl2 _ (1365/512) (isub (-8903774611/10000000000) (-8876760337/10000000000) (imul_py (-8890286763/10000000000) (-1778049637/2000000000) pt251.1 hd28.1 (by norm_num)) (imul_px (-1685981/1250000000) (1685981/1250000000) pt251.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (115117627/250000000) := sin_encl2 _ (1365/512) (iadd (227615271/500000000) (115117627/250000000) (imul_nn (1144623829/2500000000) (286157199/625000000) pt251.2 hd28.1 (by norm_num)) (imul_nx (-3273737/1250000000) (3273737/1250000000) pt251.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-8903774611/10000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8876760337/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (227615271/500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (115117627/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-729093103/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1434959013/10000000000) := imul_px (-729093103/5000000000) (-1434959013/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (735895917/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (754120329/10000000000) := imul_nn (735895917/10000000000) (754120329/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (887691287/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (301006151/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (60978367/156250000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4492577079/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-85980761/1250000000) (-201117557/5000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (54630185519/10000000000) (31448039553/5000000000) hT hI28 (by norm_num)
  have e3 := icmul (-5103651721/1250000000) (-10044713091/2500000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (13113125663/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (5578747907/2500000000) := iadd (13113125663/10000000000) (5578747907/2500000000) (iadd (53942339431/10000000000) (7811730499/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12426215147/10000000000) (2107043057/1000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-2053248119/10000000000) (-1768372643/10000000000) hM hI28 (by norm_num)
  have f3 := icmul (5151271419/2500000000) (5278842303/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-3460390711/5000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (2518593013/10000000000) := isub (-3460390711/5000000000) (2518593013/10000000000) (isub (1419458779/1000000000) (23123678689/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (139/256) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (11/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (325107901/5000000000) (133287333/2000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (5150665059/5000000000) (5278842303/5000000000) hT hi28 (by norm_num)
  have hY := iadd (34223581/31250000) (11224121271/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5103651721/2500000000) (-10043530721/5000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-344656557/10000000000) (-333452837/10000000000) hM hi28 (by norm_num)
  have hYI := isub (-20081154047/10000000000) (-3948480977/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2499389649/10000000000) (-615081787/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962499389649/10000000000) (-490499732131/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (12029833793/10000000000) (21/16) hT h2s (by norm_num)
  have g1 := imul_nx (140769402299/5000000000) (286168953927/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (885270557/10000000000) (247445733/2500000000) hwi hi28 (by norm_num)
  have hZ := iadd (56484815031/2000000000) (287158736859/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-478467349/2500000000) (-863115921/5000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-147996068539/10000000000) (-28876540013/2000000000) hw hi28 (by norm_num)
  have hZI := isub (142468830669/10000000000) (146269836697/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8341612869/10000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (8846928883/5000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (843608849/2500000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (3248624233/2500000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8341612869/10000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (843608849/2500000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (139/256) (35/64) (14) (2747633/16777216) (8341612869/10000000000) (843608849/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp261 rp262 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt260.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt260.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt260.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt260.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3306592919/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6591010031/10000000000) := imul_px (-3306592919/5000000000) (-6591010031/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-891190461/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1761588589/10000000000) := imul_px (-891190461/5000000000) (-1761588589/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1693407081/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3408989969/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-891190461/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1761588589/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp264 rp265 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt263.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt263.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt263.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt263.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5146337669/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2558586663/5000000000) := imul_px (-5146337669/10000000000) (-2558586663/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (377132251/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (956539797/5000000000) := imul_nn (377132251/2000000000) (956539797/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1759523507/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1708183357/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (103280333/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (30298201/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp267 rp268 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt266.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt266.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt266.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt266.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4028254109/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2030711043/5000000000) := imul_nn (4028254109/10000000000) (2030711043/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2323641227/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1177884283/5000000000) := imul_nn (2323641227/10000000000) (1177884283/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1134365301/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2353238729/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (60673039/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2507259571/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp270 rp271 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt269.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt269.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt269.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt269.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1821615527/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3609021173/10000000000) := imul_px (-1821615527/5000000000) (-3609021173/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-500569721/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1968975223/10000000000) := imul_px (-500569721/2500000000) (-1968975223/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-343625113/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-313945611/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (106160669/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (134571087/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp273 rp274 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt272.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt272.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt272.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt272.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3710489729/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (233669229/625000000) := imul_nn (3710489729/10000000000) (233669229/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-357385867/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-331968673/10000000000) := imul_px (-357385867/10000000000) (-331968673/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2335989277/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (124146261/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (67256809/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (8252627/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp276 rp277 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt275.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt275.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt275.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt275.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-204691717/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-321012079/2000000000) := imul_px (-204691717/1250000000) (-321012079/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (301377723/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1523803467/5000000000) := imul_nn (301377723/1000000000) (1523803467/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (698455541/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (35114593/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3081034039/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3253922609/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp279 rp280 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt278.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt278.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt278.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt278.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-227322777/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-559635003/2500000000) := imul_px (-227322777/1000000000) (-559635003/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-284849343/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2244101971/10000000000) := imul_px (-284849343/1250000000) (-2244101971/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1574772229/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1360675187/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (160447859/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (504910319/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp282 rp283 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt281.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt281.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt281.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt281.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (563922209/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1144924219/5000000000) := imul_nn (563922209/2500000000) (1144924219/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1966343699/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1932534431/10000000000) := imul_px (-1966343699/10000000000) (-1932534431/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (680916607/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (929173251/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-291026101/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-922713793/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp285 rp286 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt284.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt284.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt284.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt284.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1012643391/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (514790407/2500000000) := imul_nn (1012643391/5000000000) (514790407/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (48414021/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1970340303/10000000000) := imul_nn (48414021/250000000) (1970340303/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2706203389/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2988334879/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (193114109/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (104762651/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp288 rp289 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt287.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt287.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt287.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt287.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-67935201/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-66359141/500000000) := imul_px (-67935201/500000000) (-66359141/500000000) hp11 hc11 (by norm_num)
  have hi11 : (46104787/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2337956679/10000000000) := imul_nn (46104787/200000000) (2337956679/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1347499369/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1661152059/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1538847893/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3385583189/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp291 rp292 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt290.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt290.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt290.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt290.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1267100357/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-20048089/80000000) := imul_px (-1267100357/5000000000) (-20048089/80000000) hp12 hc12 (by norm_num)
  have hi12 : (-445354151/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-209787553/5000000000) := imul_px (-445354151/10000000000) (-209787553/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-237340269/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-422429533/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (526468327/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2966008083/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp294 rp295 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt293.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt293.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt293.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt293.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-43460867/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-26705603/400000000) := imul_px (-43460867/625000000) (-26705603/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-118253197/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2335430511/10000000000) := imul_px (-118253197/500000000) (-2335430511/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1882075217/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1512499141/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (53455539/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (157644393/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp297 rp298 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt296.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt296.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt296.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt296.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (397845173/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (324700869/2000000000) := imul_nn (397845173/2500000000) (324700869/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1729766599/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-848754859/5000000000) := imul_px (-1729766599/10000000000) (-848754859/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-11627781/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (27751301/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-182811113/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-533466073/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp300 rp301 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt299.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt299.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt299.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt299.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2224603097/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (450273287/2000000000) := imul_nn (2224603097/10000000000) (450273287/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (159061569/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (42796763/1250000000) := imul_nn (159061569/5000000000) (42796763/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (483477143/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2362371639/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-572182883/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-362279021/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp303 rp304 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt302.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt302.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt302.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt302.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1073702409/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1103705331/10000000000) := imul_nn (1073702409/10000000000) (1103705331/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (93862943/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1908249241/10000000000) := imul_nn (93862943/500000000) (1908249241/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3007610981/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (346607697/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (366446547/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1183691199/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp306 rp307 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt305.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt305.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt305.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt305.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-344122683/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-82679737/1250000000) := imul_px (-344122683/5000000000) (-82679737/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (397399857/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (503923109/2500000000) := imul_nn (397399857/2000000000) (503923109/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (463873123/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1402319537/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2719892379/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (639876727/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp309 rp310 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt308.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt308.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt308.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt308.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-372147033/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1831119857/10000000000) := imul_px (-372147033/2000000000) (-1831119857/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (870249169/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (35940323/400000000) := imul_nn (870249169/10000000000) (35940323/400000000) hp18 hs18 (by norm_num)
  have hS18 : (9172609/200000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (973519217/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (897535387/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (409789171/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp312 rp313 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt311.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt311.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt311.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt311.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1906974619/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-939621479/5000000000) := imul_px (-1906974619/10000000000) (-939621479/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-308163559/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-590767769/10000000000) := imul_px (-308163559/5000000000) (-590767769/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1448344169/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-905723741/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (297381443/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3507123941/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp315 rp316 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt314.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt314.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt314.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt314.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-63523879/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-493994681/5000000000) := imul_px (-63523879/625000000) (-493994681/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1666296391/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-204605319/1250000000) := imul_px (-1666296391/10000000000) (-204605319/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-2464726233/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1893713103/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1307518039/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1870281389/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp318 rp319 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt317.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt317.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt317.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt317.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (245205243/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (26762971/1000000000) := imul_nn (245205243/10000000000) (26762971/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-468910287/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-462697327/2500000000) := imul_px (-468910287/2500000000) (-462697327/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-221952099/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1626083393/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-568123109/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (19492081/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp321 rp322 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt320.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt320.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt320.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt320.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (128350003/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (32813369/250000000) := imul_nn (128350003/1000000000) (32813369/250000000) hp22 hc22 (by norm_num)
  have hi22 : (-6546633/50000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1280297587/10000000000) := imul_px (-6546633/50000000) (-1280297587/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-5850131/62500000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-313548633/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1877449709/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-630402753/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp324 rp325 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt323.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt323.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt323.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt323.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (438264397/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (355564341/2000000000) := imul_nn (438264397/2500000000) (355564341/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-75441019/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-279280903/10000000000) := imul_px (-75441019/2500000000) (-279280903/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (204259157/2500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (91517067/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-435842757/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1540086409/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2950647/16777216) := rpow_mid 24 (by norm_num) rp327 rp328 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt326.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt326.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt326.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt326.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (6293367/40000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (80054311/500000000) := imul_nn (6293367/40000000) (80054311/500000000) hp24 hc24 (by norm_num)
  have hi24 : (179706913/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (745304193/10000000000) := imul_nn (179706913/2500000000) (745304193/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1195189189/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (766339823/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1460386133/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-99347777/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2885505/16777216) := rpow_mid 25 (by norm_num) rp330 rp331 h1 h2
  have hx25r : (5757361772253195763/128000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368558063071686966401/8192000000000000000) := imul_nn (5757361772253195763/128000000000000000) (368558063071686966401/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1045521/1048576) (1056751/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2053/2048) (5615/1048576) (by norm_num) hx25
  have hc25r : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5427593527/10000000000) := cos_encl2 _ (2053/2048) (isub (1067451161/2000000000) (5427593527/10000000000) (imul_nn (33639913/62500000) (1345615813/2500000000) pt329.1 hd25.1 (by norm_num)) (imul_px (-1805211/400000000) (1805211/400000000) pt329.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1057087273/1250000000) := sin_encl2 _ (2053/2048) (iadd (1679786489/2000000000) (1057087273/1250000000) (imul_nn (8427754897/10000000000) (2106968933/2500000000) pt329.2 hd25.1 (by norm_num)) (imul_px (-7205613/2500000000) (7205613/2500000000) pt329.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1067451161/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5427593527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1679786489/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1057087273/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (453240341/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (9334891/100000000) := imul_nn (453240341/5000000000) (9334891/100000000) hp25 hc25 (by norm_num)
  have hi25 : (285295301/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1454463297/10000000000) := imul_nn (285295301/2000000000) (1454463297/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (164842953/500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (499856049/1250000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-8477407/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (659681081/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-905989089/5000000000) (-296202181/2000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-236976227/5000000000) (4610157721/5000000000) hT hI25 (by norm_num)
  have e3 := icmul (453240341/200000000) (9334891/4000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (10188043209/5000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (31076532037/10000000000) := iadd (10188043209/5000000000) (31076532037/10000000000) (iadd (-285741329/1250000000) (7739304537/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46069097939/10000000000) (55891618901/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-29891799/1000000000) (15365301/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (285295301/80000000) (1454463297/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (9692150213/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (10264312133/5000000000) := isub (9692150213/10000000000) (10264312133/5000000000) (isub (23026866319/5000000000) (56190536891/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-422987249/10000000000) (-203604059/5000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (1245816181/625000000) (4065785963/2000000000) hT hi25 (by norm_num)
  have hY := iadd (19510071647/10000000000) (19921721697/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12666828201/10000000000) (3261827651/2500000000) hT hr25 (by norm_num)
  have v2 := imul_py (-329526841/5000000000) (-80099999/1250000000) hM hi25 (by norm_num)
  have hYI := isub (13307628193/10000000000) (6853182143/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956041089447/10000000000) (-244385100603/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (13100280761/10000000000) (14195318223/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1426517997/78125000) (-44306074533/2500000000) hw hr25 (by norm_num)
  have g2 := imul_nn (1868724271/10000000000) (412931387/2000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-36145115869/2000000000) (-175159641197/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1187515143/10000000000) (331279371/2500000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-284498997203/10000000000) (-55777536669/2000000000) hw hi25 (by norm_num)
  have hZI := isub (35009399811/1250000000) (285824114687/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9812806971/10000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (2592203843/1250000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (29473063/78125000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (14827557219/10000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9812806971/10000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (29473063/78125000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (35/64) (141/256) (114499/8192) (2885505/16777216) (9812806971/10000000000) (29473063/78125000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp261 rp262 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt332.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt332.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt332.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt332.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3304566877/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1646592509/2500000000) := imul_px (-3304566877/5000000000) (-1646592509/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-449885969/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-444163563/2500000000) := imul_px (-449885969/2500000000) (-444163563/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1695433123/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (853407491/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-449885969/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-444163563/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp264 rp265 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt333.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt333.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt333.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt333.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5152920741/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2561756921/5000000000) := imul_px (-5152920741/10000000000) (-2561756921/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (933876979/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1895885887/10000000000) := imul_nn (933876979/5000000000) (1895885887/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-352410899/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-854941939/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (34105041/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (23846327/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp267 rp268 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt334.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt334.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt334.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt334.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4018056019/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (126593081/312500000) := imul_nn (4018056019/10000000000) (126593081/312500000) hp4 hc4 (by norm_num)
  have hi4 : (2341604721/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (474661779/2000000000) := imul_nn (2341604721/10000000000) (474661779/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (564000381/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1170547357/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2409814803/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (249254053/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp270 rp271 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt335.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt335.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt335.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt335.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-56756281/156250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3598416303/10000000000) := imul_px (-56756281/156250000) (-3598416303/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-505378633/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-497158277/2500000000) := imul_px (-505378633/2500000000) (-497158277/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-68820023/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1257321589/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (388300271/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (251953711/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp273 rp274 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt336.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt336.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt336.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt336.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (928130257/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1870293569/5000000000) := imul_nn (928130257/2500000000) (1870293569/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-335311131/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-310383099/10000000000) := imul_px (-335311131/10000000000) (-310383099/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (292015071/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2483265549/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2649457/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (193524323/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp276 rp277 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt337.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt337.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt337.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt337.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1656577627/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-812212413/5000000000) := imul_px (-1656577627/10000000000) (-812212413/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (375438631/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3037171069/10000000000) := imul_nn (375438631/1250000000) (3037171069/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (679542941/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (858840723/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (764124547/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (100959231/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp279 rp280 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt338.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt338.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt338.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt338.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2257669763/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2170972/9765625) := imul_px (-2257669763/10000000000) (-2170972/9765625) hp8 hc8 (by norm_num)
  have hi8 : (-573532551/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-564875419/2500000000) := imul_px (-573532551/2500000000) (-564875419/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-789063411/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-272846921/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (47647999/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (242798429/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp282 rp283 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt339.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt339.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt339.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt339.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2269746557/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (576056091/2500000000) := imul_nn (2269746557/10000000000) (576056091/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-121863623/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-957832659/5000000000) := imul_px (-121863623/625000000) (-957832659/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (138323947/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (939989759/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9276953/78125000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-472235801/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp285 rp286 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt340.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt340.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt340.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt340.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2010178181/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1021811663/5000000000) := imul_nn (2010178181/10000000000) (1021811663/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1952658997/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (993015069/5000000000) := imul_nn (1952658997/10000000000) (993015069/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (675449479/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (596722617/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (765209013/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (130194817/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp288 rp289 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt341.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt341.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt341.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt341.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-344263017/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-67251403/500000000) := imul_px (-344263017/2500000000) (-67251403/500000000) hp11 hc11 (by norm_num)
  have hi11 : (1147264853/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2327543029/10000000000) := imul_nn (1147264853/5000000000) (2327543029/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (165593231/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (65543401/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3059738719/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (673820313/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp291 rp292 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt342.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt342.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt342.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt342.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1265410419/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-250248153/1000000000) := imul_px (-1265410419/5000000000) (-250248153/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (-29071921/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-27445529/625000000) := imul_px (-29071921/625000000) (-27445529/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-120607499/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-172779301/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2594587983/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2929973101/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp294 rp295 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt343.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt343.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt343.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt343.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-135081057/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-324270849/5000000000) := imul_px (-135081057/2000000000) (-324270849/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2370478057/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2341167223/10000000000) := imul_px (-2370478057/10000000000) (-2341167223/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-75259211/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1512438203/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (112054963/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (294402939/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp297 rp298 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt344.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt344.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt344.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt344.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1605467033/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1637755161/10000000000) := imul_nn (1605467033/10000000000) (1637755161/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-858213631/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-105252933/625000000) := imul_px (-858213631/5000000000) (-105252933/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-138006621/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (62658479/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-186539667/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-21904821/200000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp300 rp301 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt345.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt345.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt345.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt345.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2221358377/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2248292887/10000000000) := imul_nn (2221358377/10000000000) (2248292887/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (338737629/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (18162789/500000000) := imul_nn (338737629/10000000000) (18162789/500000000) hp15 hs15 (by norm_num)
  have hS15 : (389069027/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (474721969/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1153579707/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-73198527/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp303 rp304 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt346.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt346.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt346.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt346.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (105728921/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (217352599/2000000000) := imul_nn (105728921/1000000000) (217352599/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (943453109/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (479397691/2500000000) := imul_nn (943453109/5000000000) (479397691/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (600526869/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (86509321/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (733326511/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (592802747/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp306 rp307 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt347.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt347.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt347.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt347.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-28269377/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-680022771/10000000000) := imul_px (-28269377/400000000) (-680022771/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (990320567/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1004679567/5000000000) := imul_nn (990320567/5000000000) (1004679567/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (28698749/125000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2780350069/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (542793529/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (798741157/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp309 rp310 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt348.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt348.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt348.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt348.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1868728043/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1839375243/10000000000) := imul_px (-1868728043/10000000000) (-1839375243/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (853338929/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (220272807/2500000000) := imul_nn (853338929/10000000000) (220272807/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (427171877/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (470487413/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1783653287/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (254753491/625000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp312 rp313 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt349.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt349.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt349.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt349.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-475253883/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-468308963/2500000000) := imul_px (-475253883/2500000000) (-468308963/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-634764221/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-76155709/1250000000) := imul_px (-634764221/10000000000) (-76155709/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-294768731/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-466130513/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2932542353/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (433351273/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp315 rp316 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt350.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt350.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt350.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt350.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-62521297/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-971681107/10000000000) := imul_px (-62521297/625000000) (-971681107/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-16760857/100000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1646467801/10000000000) := imul_px (-16760857/100000000) (-1646467801/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2474184407/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1903942133/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1256456653/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1820342383/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp318 rp319 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt351.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt351.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt351.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt351.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (52688659/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (142877779/5000000000) := imul_nn (52688659/2000000000) (142877779/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-936553047/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-924070679/5000000000) := imul_px (-936553047/5000000000) (-924070679/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-276342639/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-64727463/400000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-616649441/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-1111959/400000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp321 rp322 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt36.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt36.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt36.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt36.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (81046673/625000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (265140569/2000000000) := imul_nn (81046673/625000000) (265140569/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1295885461/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-253396969/2000000000) := imul_px (-1295885461/10000000000) (-253396969/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-114249293/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-29248373/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-956267451/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-64739191/500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp324 rp325 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt352.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt352.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt352.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt352.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1756147823/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1780766601/10000000000) := imul_nn (1756147823/10000000000) (1780766601/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-141375429/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-260333139/10000000000) := imul_px (-141375429/5000000000) (-260333139/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (842153479/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1488282871/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1715067/7812500) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1555116959/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2950647/16777216) := rpow_mid 24 (by norm_num) rp327 rp328 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt353.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt353.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt353.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt353.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (62635079/400000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (796686663/5000000000) := imul_nn (62635079/400000000) (796686663/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (735350849/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (761249279/10000000000) := imul_nn (735350849/10000000000) (761249279/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1204015227/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3081656197/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1459934911/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-4961673/62500000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2885505/16777216) := rpow_mid 25 (by norm_num) rp330 rp331 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt354.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt354.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt354.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt354.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (890806967/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (91811277/1000000000) := imul_nn (890806967/10000000000) (91811277/1000000000) hp25 hc25 (by norm_num)
  have hi25 : (1436175237/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (183045207/1250000000) := imul_nn (1436175237/10000000000) (183045207/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (3298837421/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3999768967/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-11879837/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (83811747/1250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2824273/16777216) := rpow_mid 26 (by norm_num) rp356 rp357 h1 h2
  have hx26r : (373048795506813465963/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186568382056775603203/4096000000000000000) := imul_nn (373048795506813465963/8192000000000000000) (186568382056775603203/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1630993/1048576) (1642735/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3197/2048) (5871/1048576) (by norm_num) hx26
  have hc26r : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (38399427/2500000000) := cos_encl2 _ (3197/2048) (isub (41621073/10000000000) (38399427/2500000000) (imul_nn (780869/80000000) (24402539/2500000000) pt355.1 hd26.1 (by norm_num)) (imul_px (-1749611/312500000) (1749611/312500000) pt355.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500017531/2500000000) := sin_encl2 _ (3197/2048) (iadd (9998820341/10000000000) (2500017531/2500000000) (imul_nn (9999366863/10000000000) (4999761801/5000000000) pt355.2 hd26.1 (by norm_num)) (imul_px (-273261/5000000000) (273261/5000000000) pt355.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (41621073/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (38399427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9998820341/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (2500017531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (1383573/2000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (12928303/5000000000) := imul_nn (1383573/2000000000) (12928303/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (830955221/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (841704847/5000000000) := imul_nn (830955221/5000000000) (841704847/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (1652877643/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (4025625573/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (102384423/625000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (235390367/1000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-456027897/2500000000) (-1485007257/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (11448158251/5000000000) (257094547/78125000) hT hI26 (by norm_num)
  have e3 := icmul (17986449/1000000000) (168067939/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (5313017351/2500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (6419073303/2000000000) := iadd (5313017351/2500000000) (6419073303/2000000000) (iadd (10536102457/5000000000) (31423094759/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2887769123/625000000) (7034893713/1250000000) hT hS26 (by norm_num)
  have f2 := imul_py (-1066612601/10000000000) (-18397201/250000000) hM hI26 (by norm_num)
  have f3 := icmul (10802417873/2500000000) (10942163011/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (792885491/2500000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (14136090813/10000000000) := isub (792885491/2500000000) (14136090813/10000000000) (isub (5867524251/1250000000) (11469152461/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-468651/400000000) (-1553817/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (23228403771/10000000000) (367725713/156250000) hT hi26 (by norm_num)
  have hY := iadd (2902085937/1250000000) (11765668999/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19338101/2000000000) (9037029/250000000) hT hr26 (by norm_num)
  have v2 := imul_py (-381397509/5000000000) (-746561331/10000000000) hM hi26 (by norm_num)
  have hYI := isub (210812959/2500000000) (562138089/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978481264413/5000000000) (-391200405389/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6551685333/5000000000) (14198665619/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-5060040907/10000000000) (-338283949/2500000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2177662853/10000000000) (478043427/2000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-1441189027/5000000000) (1037081339/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4532367/5000000000) (36712931/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-329436969183/10000000000) (-65014003863/2000000000) hw hi26 (by norm_num)
  have hZI := isub (325079084049/10000000000) (164736841057/5000000000) g3 g4 (by norm_num)
  have hPR2 : (9477162013/10000000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (10245173373/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (228207751/625000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (14770470287/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9477162013/10000000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (228207751/625000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (35/64) (141/256) (57263/4096) (2824273/16777216) (9477162013/10000000000) (228207751/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp358 rp359 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt260.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt260.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt260.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt260.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6595304249/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3286594209/5000000000) := imul_px (-6595304249/10000000000) (-3286594209/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1777561489/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1756825381/10000000000) := imul_px (-1777561489/10000000000) (-1756825381/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3404695751/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1713405791/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1777561489/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1756825381/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp360 rp361 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt263.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt263.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt263.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt263.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-640537421/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2547630311/5000000000) := imul_px (-640537421/1250000000) (-2547630311/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1877586497/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1904887161/10000000000) := imul_nn (1877586497/10000000000) (1904887161/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1719603617/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-20855613/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6251563/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7403089/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp362 rp363 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt266.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt266.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt266.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt266.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2003249793/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (161579523/400000000) := imul_nn (2003249793/5000000000) (161579523/400000000) hp4 hc4 (by norm_num)
  have hi4 : (2311092439/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (146440379/625000000) := imul_nn (2311092439/10000000000) (146440379/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2286895969/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (474207807/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2411117447/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (622776961/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp364 rp365 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt269.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt269.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt269.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt269.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3620398621/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-112075093/312500000) := imul_px (-3620398621/10000000000) (-112075093/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-397946087/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1956635403/10000000000) := imul_px (-397946087/2000000000) (-1956635403/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-333375663/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1215363941/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (105346753/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (534472441/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp366 rp367 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt272.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt272.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt272.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt272.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3684610669/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3712631427/10000000000) := imul_nn (3684610669/10000000000) (3712631427/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-17744661/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-65930667/2000000000) := imul_px (-17744661/500000000) (-65930667/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2351108017/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1248633743/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2077931/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (102409553/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp368 rp369 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt275.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt275.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt275.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt275.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-812566829/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1592906231/10000000000) := imul_px (-812566829/5000000000) (-1592906231/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (186934731/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1512264601/5000000000) := imul_nn (186934731/625000000) (1512264601/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (725974359/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (180872251/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (191090593/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (807337077/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp370 rp371 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt278.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt278.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt278.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt278.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2254837889/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-555107563/2500000000) := imul_px (-2254837889/10000000000) (-555107563/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2260359827/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-445189443/2000000000) := imul_px (-2260359827/10000000000) (-445189443/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-152886353/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1316068997/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (797089661/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1003401093/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp372 rp373 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt281.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt281.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt281.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt281.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1118205591/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1135139543/5000000000) := imul_nn (1118205591/5000000000) (1135139543/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-974769531/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-479004633/2500000000) := imul_px (-974769531/5000000000) (-479004633/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (176886913/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (954210089/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1152449401/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-912617439/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp374 rp375 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt284.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt284.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt284.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt284.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2007152163/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (510180911/2500000000) := imul_nn (2007152163/10000000000) (510180911/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1919220681/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (488174409/2500000000) := imul_nn (1919220681/10000000000) (488174409/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (542939963/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2994933733/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (9584641/125000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1040080197/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp376 rp377 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt287.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt287.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt287.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt287.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1346036749/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-328702357/2500000000) := imul_px (-1346036749/10000000000) (-328702357/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2283747487/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2316159783/10000000000) := imul_nn (2283747487/10000000000) (2316159783/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (684331533/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (336024861/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3050518767/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (167811999/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp378 rp379 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt290.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt290.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt290.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt290.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1254860723/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1240901707/5000000000) := imul_px (-1254860723/5000000000) (-1240901707/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-17642089/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-41552207/1000000000) := imul_px (-17642089/400000000) (-41552207/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-57052919/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-801679109/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1304733271/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (294071791/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp380 rp381 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt293.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt293.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt293.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt293.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-688441419/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-660984253/10000000000) := imul_px (-688441419/10000000000) (-660984253/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-18292857/78125000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-72254631/312500000) := imul_px (-18292857/78125000) (-72254631/312500000) hp13 hs13 (by norm_num)
  have hS13 : (-1829499799/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-731331681/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (133990423/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (314284859/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp382 rp383 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt296.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt296.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt296.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt296.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (393764979/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1606854033/10000000000) := imul_nn (393764979/2500000000) (1606854033/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-428006621/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-52503141/312500000) := imul_px (-428006621/2500000000) (-52503141/312500000) hp14 hs14 (by norm_num)
  have hS14 : (-254439883/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (144190671/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-722022819/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-525765397/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp384 rp385 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt299.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt299.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt299.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt299.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (550298753/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2227675859/10000000000) := imul_nn (550298753/2500000000) (2227675859/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (314775731/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (169385693/5000000000) := imul_nn (314775731/10000000000) (169385693/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1946755129/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (237186653/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1129269907/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-44547463/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp386 rp387 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt302.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt302.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt302.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt302.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1062136267/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (54590821/500000000) := imul_nn (1062136267/10000000000) (54590821/500000000) hp16 hc16 (by norm_num)
  have hi16 : (1857036643/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1887693931/10000000000) := imul_nn (1857036643/10000000000) (1887693931/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (752222849/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (69273659/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (45485421/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1174934523/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp388 rp389 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt305.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt305.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt305.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt305.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-680670271/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-327078957/5000000000) := imul_px (-680670271/10000000000) (-327078957/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1965129781/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (15574273/78125000) := imul_nn (1965129781/10000000000) (15574273/78125000) hp17 hs17 (by norm_num)
  have hS17 : (18625769/80000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (702381259/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2692896517/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3168441467/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp390 rp391 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt308.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt308.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt308.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt308.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1839844683/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-362112337/2000000000) := imul_px (-1839844683/10000000000) (-362112337/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (107559849/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (888420521/10000000000) := imul_nn (107559849/1250000000) (888420521/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (244188221/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (998963351/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3553375309/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1014215497/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp392 rp393 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt311.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt311.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt311.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt311.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-942583543/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-928876133/5000000000) := imul_px (-942583543/5000000000) (-928876133/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-152319751/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-146002963/2500000000) := imul_px (-152319751/2500000000) (-146002963/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-349197661/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-171757783/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (588819261/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (434106267/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp394 rp395 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt314.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt314.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt314.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt314.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-251139369/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-976495309/10000000000) := imul_px (-251139369/2500000000) (-976495309/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-16469107/100000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-808899941/5000000000) := imul_px (-16469107/100000000) (-808899941/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-60033703/250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-7169079/39062500) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (259437121/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (927525127/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp396 rp397 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt317.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt317.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt317.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt317.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (15144149/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (6611643/250000000) := imul_nn (15144149/625000000) (6611643/250000000) hp21 hc21 (by norm_num)
  have hi21 : (-92673341/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1828908961/10000000000) := imul_px (-92673341/500000000) (-1828908961/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-269880217/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-196352313/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-111256243/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (26141293/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp398 rp399 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt320.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt320.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt320.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt320.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (317023943/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1296781947/10000000000) := imul_nn (317023943/2500000000) (1296781947/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1293612291/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-252986353/2000000000) := imul_px (-1293612291/10000000000) (-252986353/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-222736491/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-274036557/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-924946753/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-154848809/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2983363/16777216) := rpow_mid 23 (by norm_num) rp400 rp401 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt323.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt323.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt323.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt323.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (432929319/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (219522463/1250000000) := imul_nn (432929319/2500000000) (219522463/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-74522651/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-137940581/5000000000) := imul_px (-74522651/2500000000) (-137940581/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (52548207/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1482143147/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-214798411/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-757335817/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2914243/16777216) := rpow_mid 24 (by norm_num) rp402 rp403 h1 h2
  have hx24r : (45474772258435237309/1024000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (363883985521112174657/8192000000000000000) := imul_nn (45474772258435237309/1024000000000000000) (363883985521112174657/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (111845/262144) (114715/262144) hx24r (by norm_num)
  have hd24 := dtrig _ (885/2048) (1435/262144) (by norm_num) hx24
  have hc24r : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (227592197/250000000) := cos_encl2 _ (885/2048) (isub (9057700297/10000000000) (227592197/250000000) (imul_nn (454031303/500000000) (9080762117/10000000000) pt326.1 hd24.1 (by norm_num)) (imul_px (-22925763/10000000000) (22925763/10000000000) pt326.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4237758507/10000000000) := sin_encl2 _ (885/2048) (iadd (4138277927/10000000000) (4237758507/10000000000) (imul_nn (2093993421/5000000000) (523506199/1250000000) pt326.2 hd24.1 (by norm_num)) (imul_px (-9941783/2000000000) (9941783/2000000000) pt326.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9057700297/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (227592197/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4138277927/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4237758507/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1553930869/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (316266521/2000000000) := imul_nn (1553930869/10000000000) (316266521/2000000000) hp24 hc24 (by norm_num)
  have hi24 : (709959217/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (736108903/10000000000) := imul_nn (709959217/10000000000) (736108903/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2394702181/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (382934469/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1438024893/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-778562731/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-344042687/2500000000) (-533195407/5000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-4019834283/2000000000) (-2719837431/2500000000) hT hI24 (by norm_num)
  have e3 := icmul (4661792607/1250000000) (948799563/250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (15818998693/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (13003120991/5000000000) := iadd (15818998693/10000000000) (13003120991/5000000000) (iadd (-21475342163/10000000000) (-5972870269/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8365672243/2500000000) (21408991097/5000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (86675929/2500000000) (129197549/2000000000) hM hI24 (by norm_num)
  have f3 := icmul (2129877651/1250000000) (2208326709/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (3030017511/2000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (2543225727/1000000000) := isub (3030017511/2000000000) (2543225727/1000000000) (isub (32816701227/10000000000) (21235639239/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-710364257/10000000000) (-17299621/250000000) hM hr24 (by norm_num)
  have u2 := imul_nn (992070941/1000000000) (10288541661/10000000000) hT hi24 (by norm_num)
  have hY := iadd (9210345153/10000000000) (9596556821/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21714059379/10000000000) (22102173089/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-165336961/5000000000) (-316153713/10000000000) hM hi24 (by norm_num)
  have hYI := isub (5507553273/2500000000) (22432847011/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956037122161/10000000000) (-977538418769/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (567678833/400000000) (7643632889/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-309314527787/10000000000) (-303805424911/10000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (1007572049/10000000000) (225061849/2000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-154153477869/5000000000) (-151340057833/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (441066831/2000000000) (1208712591/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-143985634023/10000000000) (-5552099283/400000000) hw hi24 (by norm_num)
  have hZI := isub (14100781623/1000000000) (29280611841/2000000000) g3 g4 (by norm_num)
  have hPR2 : (9950210019/10000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (20350096783/10000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2211637261/5000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (373137367/250000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9950210019/10000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2211637261/5000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (141/256) (71/128) (114499/8192) (2914243/16777216) (9950210019/10000000000) (2211637261/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

end RB2_H_c67
end EM

#print axioms EM.RB2_H_c67.tile0
#print axioms EM.RB2_H_c67.tile1
#print axioms EM.RB2_H_c67.tile2
#print axioms EM.RB2_H_c67.tile3
#print axioms EM.RB2_H_c67.tile4
#print axioms EM.RB2_H_c67.tile5
#print axioms EM.RB2_H_c67.tile6
#print axioms EM.RB2_H_c67.tile7
#print axioms EM.RB2_H_c67.tile8
#print axioms EM.RB2_H_c67.tile9
