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
namespace RB2_H_c68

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

theorem pt0 : ((-2412955471/2500000000) ≤ Real.cos (109/32) ∧ Real.cos (109/32) ≤ (-9651821883/10000000000)) ∧ ((-653946401/2500000000) ≤ Real.sin (109/32) ∧ Real.sin (109/32) ≤ (-2615785603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 142 256 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (11452975/16777216) :=
  rpow_hi 2 (by norm_num) (141/256) 141 256 (11452975/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-75120551/80000000) ≤ Real.cos (5715/2048) ∧ Real.cos (5715/2048) ≤ (-4695034437/5000000000)) ∧ ((859745839/2500000000) ≤ Real.sin (5715/2048) ∧ Real.sin (5715/2048) ≤ (3438983357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 142 256 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2290185/4194304) :=
  rpow_hi 3 (by norm_num) (141/256) 141 256 (2290185/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 142 256 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3909189/8388608) :=
  rpow_hi 4 (by norm_num) (141/256) 141 256 (3909189/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 142 256 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6914177/16777216) :=
  rpow_hi 5 (by norm_num) (141/256) 141 256 (6914177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9962691541/10000000000) ≤ Real.cos (12691/2048) ∧ Real.cos (12691/2048) ≤ (4981345771/5000000000)) ∧ ((-172600957/2000000000) ≤ Real.sin (12691/2048) ∧ Real.sin (12691/2048) ≤ (-53937799/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 142 256 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6253583/16777216) :=
  rpow_hi 6 (by norm_num) (141/256) 141 256 (6253583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1193213727/2500000000) ≤ Real.cos (1059/512) ∧ Real.cos (1059/512) ≤ (-4772854907/10000000000)) ∧ ((8787482917/10000000000) ≤ Real.sin (1059/512) ∧ Real.sin (1059/512) ≤ (4393741459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 142 256 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (5744549/16777216) :=
  rpow_hi 7 (by norm_num) (141/256) 141 256 (5744549/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-7013790511/10000000000) ≤ Real.cos (8059/2048) ∧ Real.cos (8059/2048) ≤ (-701379051/1000000000)) ∧ ((-7127884867/10000000000) ≤ Real.sin (8059/2048) ∧ Real.sin (8059/2048) ≤ (-3563942433/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 142 256 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1334305/4194304) :=
  rpow_hi 8 (by norm_num) (141/256) 141 256 (1334305/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((238682229/312500000) ≤ Real.cos (11431/2048) ∧ Real.cos (11431/2048) ≤ (7637831329/10000000000)) ∧ ((-1613682369/2500000000) ≤ Real.sin (11431/2048) ∧ Real.sin (11431/2048) ≤ (-258189179/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 142 256 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1250493/4194304) :=
  rpow_hi 9 (by norm_num) (141/256) 141 256 (1250493/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((448260561/625000000) ≤ Real.cos (1579/2048) ∧ Real.cos (1579/2048) ≤ (7172168977/10000000000)) ∧ ((3484249997/5000000000) ≤ Real.sin (1579/2048) ∧ Real.sin (1579/2048) ≤ (1393699999/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 142 256 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2359983/8388608) :=
  rpow_hi 10 (by norm_num) (141/256) 141 256 (2359983/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-5074570187/10000000000) ≤ Real.cos (4307/2048) ∧ Real.cos (4307/2048) ≤ (-2537285093/5000000000)) ∧ ((8616770707/10000000000) ≤ Real.sin (4307/2048) ∧ Real.sin (4307/2048) ≤ (2154192677/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 142 256 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2239291/8388608) :=
  rpow_hi 11 (by norm_num) (141/256) 141 256 (2239291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 142 256 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1067253/4194304) :=
  rpow_hi 12 (by norm_num) (141/256) 141 256 (1067253/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1352500301/5000000000) ≤ Real.cos (4545/1024) ∧ Real.cos (4545/1024) ≤ (-2705000601/10000000000)) ∧ ((-481359979/500000000) ≤ Real.sin (4545/1024) ∧ Real.sin (4545/1024) ≤ (-9627199579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 142 256 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (127653/524288) :=
  rpow_hi 13 (by norm_num) (141/256) 141 256 (127653/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((6901759091/10000000000) ≤ Real.cos (11211/2048) ∧ Real.cos (11211/2048) ≤ (1725439773/2500000000)) ∧ ((-361820817/500000000) ≤ Real.sin (11211/2048) ∧ Real.sin (11211/2048) ≤ (-7236416339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 142 256 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3921519/16777216) :=
  rpow_hi 14 (by norm_num) (141/256) 141 256 (3921519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9878936499/10000000000) ≤ Real.cos (319/2048) ∧ Real.cos (319/2048) ≤ (19757873/20000000)) ∧ ((1551326413/10000000000) ≤ Real.sin (319/2048) ∧ Real.sin (319/2048) ≤ (775663207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 142 256 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3775297/16777216) :=
  rpow_hi 15 (by norm_num) (141/256) 141 256 (3775297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((981898703/2000000000) ≤ Real.cos (1083/1024) ∧ Real.cos (1083/1024) ≤ (1227373379/2500000000)) ∧ ((2177970291/2500000000) ≤ Real.sin (1083/1024) ∧ Real.sin (1083/1024) ≤ (1742376233/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 142 256 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (56929/262144) :=
  rpow_hi 16 (by norm_num) (141/256) 141 256 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-328275303/1000000000) ≤ Real.cos (1951/1024) ∧ Real.cos (1951/1024) ≤ (-3282753029/10000000000)) ∧ ((9445820903/10000000000) ≤ Real.sin (1951/1024) ∧ Real.sin (1951/1024) ≤ (1180727613/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 142 256 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1761903/8388608) :=
  rpow_hi 17 (by norm_num) (141/256) 141 256 (1761903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9058174579/10000000000) ≤ Real.cos (2769/1024) ∧ Real.cos (2769/1024) ≤ (-4529087289/5000000000)) ∧ ((4236681873/10000000000) ≤ Real.sin (2769/1024) ∧ Real.sin (2769/1024) ≤ (2118340937/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 142 256 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3414599/16777216) :=
  rpow_hi 18 (by norm_num) (141/256) 141 256 (3414599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 142 256 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1657207/8388608) :=
  rpow_hi 19 (by norm_num) (141/256) 141 256 (1657207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2551919559/5000000000) ≤ Real.cos (4277/1024) ∧ Real.cos (4277/1024) ≤ (-5103839117/10000000000)) ∧ ((-8599466627/10000000000) ≤ Real.sin (4277/1024) ∧ Real.sin (4277/1024) ≤ (-4299733313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 142 256 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3222087/16777216) :=
  rpow_hi 20 (by norm_num) (141/256) 141 256 (3222087/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((9123393/62500000) ≤ Real.cos (9951/2048) ∧ Real.cos (9951/2048) ≤ (1459742881/10000000000)) ∧ ((-9892883843/10000000000) ≤ Real.sin (9951/2048) ∧ Real.sin (9951/2048) ≤ (-4946441921/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 142 256 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1568327/8388608) :=
  rpow_hi 21 (by norm_num) (141/256) 141 256 (1568327/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (71/128) 142 256 (3020609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3057307/16777216) :=
  rpow_hi 22 (by norm_num) (141/256) 141 256 (3057307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (71/128) 142 256 (2947041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2983363/16777216) :=
  rpow_hi 23 (by norm_num) (141/256) 141 256 (2983363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((4518670809/5000000000) ≤ Real.cos (453/1024) ∧ Real.cos (453/1024) ≤ (9037341619/10000000000)) ∧ ((2140470537/5000000000) ≤ Real.sin (453/1024) ∧ Real.sin (453/1024) ≤ (171237643/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (71/128) 142 256 (719571/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2914243/16777216) :=
  rpow_hi 24 (by norm_num) (141/256) 141 256 (2914243/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((264581031/500000000) ≤ Real.cos (2075/2048) ∧ Real.cos (2075/2048) ≤ (5291620621/10000000000)) ∧ ((8485207787/10000000000) ≤ Real.sin (2075/2048) ∧ Real.sin (2075/2048) ≤ (2121301947/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (71/128) 142 256 (1406921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2849451/16777216) :=
  rpow_hi 25 (by norm_num) (141/256) 141 256 (2849451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-4823347261/5000000000) ≤ Real.cos (1745/512) ∧ Real.cos (1745/512) ≤ (-9646694521/10000000000)) ∧ ((-1317315909/5000000000) ≤ Real.sin (1745/512) ∧ Real.sin (1745/512) ≤ (-2634631817/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (141/256) 141 256 (5726485/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 140 256 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9403430729/10000000000) ≤ Real.cos (5723/2048) ∧ Real.cos (5723/2048) ≤ (-1175428841/1250000000)) ∧ ((425284657/1250000000) ≤ Real.sin (5723/2048) ∧ Real.sin (5723/2048) ≤ (3402277257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (141/256) 141 256 (9160735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 140 256 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((1722366721/2000000000) ≤ Real.cos (273/512) ∧ Real.cos (273/512) ≤ (4305916803/5000000000)) ∧ ((5082944219/10000000000) ≤ Real.sin (273/512) ∧ Real.sin (273/512) ≤ (254147211/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (141/256) 141 256 (7818373/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 140 256 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-8718998019/10000000000) ≤ Real.cos (3741/1024) ∧ Real.cos (3741/1024) ≤ (-4359499009/5000000000)) ∧ ((-195873729/400000000) ≤ Real.sin (3741/1024) ∧ Real.sin (3741/1024) ≤ (-612105403/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (141/256) 141 256 (1728543/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 140 256 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((249189429/250000000) ≤ Real.cos (12703/2048) ∧ Real.cos (12703/2048) ≤ (9967577161/10000000000)) ∧ ((-402307579/5000000000) ≤ Real.sin (12703/2048) ∧ Real.sin (12703/2048) ≤ (-804615157/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (141/256) 141 256 (3126789/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 140 256 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-4828538299/10000000000) ≤ Real.cos (4249/2048) ∧ Real.cos (4249/2048) ≤ (-2414269149/5000000000)) ∧ ((8757009643/10000000000) ≤ Real.sin (4249/2048) ∧ Real.sin (4249/2048) ≤ (2189252411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (141/256) 141 256 (179517/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 140 256 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-6964901239/10000000000) ≤ Real.cos (8073/2048) ∧ Real.cos (8073/2048) ≤ (-3482450619/5000000000)) ∧ ((-1435132757/2000000000) ≤ Real.sin (8073/2048) ∧ Real.sin (8073/2048) ≤ (-896957973/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (141/256) 141 256 (5337215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 140 256 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((3840888327/5000000000) ≤ Real.cos (11445/2048) ∧ Real.cos (11445/2048) ≤ (1536355331/2000000000)) ∧ ((-6402367331/10000000000) ≤ Real.sin (11445/2048) ∧ Real.sin (11445/2048) ≤ (-640236733/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (141/256) 141 256 (5001967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 140 256 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((3560469121/5000000000) ≤ Real.cos (797/1024) ∧ Real.cos (797/1024) ≤ (7120938243/10000000000)) ∧ ((140416863/200000000) ≤ Real.sin (797/1024) ∧ Real.sin (797/1024) ≤ (7020843151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (141/256) 141 256 (4719961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 140 256 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-5145920469/10000000000) ≤ Real.cos (1081/512) ∧ Real.cos (1081/512) ≤ (-1286480117/2500000000)) ∧ ((4287175717/5000000000) ≤ Real.sin (1081/512) ∧ Real.sin (1081/512) ≤ (1714870287/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (141/256) 141 256 (4478577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 140 256 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2456859157/2500000000) ≤ Real.cos (6815/2048) ∧ Real.cos (6815/2048) ≤ (-9827436627/10000000000)) ∧ ((-924863413/5000000000) ≤ Real.sin (6815/2048) ∧ Real.sin (6815/2048) ≤ (-73989073/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (141/256) 141 256 (4269007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 140 256 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-2624995051/10000000000) ≤ Real.cos (9107/2048) ∧ Real.cos (9107/2048) ≤ (-52499901/200000000)) ∧ ((-9649321271/10000000000) ≤ Real.sin (9107/2048) ∧ Real.sin (9107/2048) ≤ (-964932127/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (141/256) 141 256 (4084891/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 140 256 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((6965093017/10000000000) ≤ Real.cos (11229/2048) ∧ Real.cos (11229/2048) ≤ (3482546509/5000000000)) ∧ ((-7175477633/10000000000) ≤ Real.sin (11229/2048) ∧ Real.sin (11229/2048) ≤ (-56058419/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (141/256) 141 256 (1960757/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 140 256 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((986492041/1000000000) ≤ Real.cos (337/2048) ∧ Real.cos (337/2048) ≤ (9864920411/10000000000)) ∧ ((25595187/156250000) ≤ Real.sin (337/2048) ∧ Real.sin (337/2048) ≤ (1638091969/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (141/256) 141 256 (943823/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 140 256 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (141/256) 141 256 (3643451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 140 256 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-3370242629/10000000000) ≤ Real.cos (3921/2048) ∧ Real.cos (3921/2048) ≤ (-842560657/2500000000)) ∧ ((4707479809/5000000000) ≤ Real.sin (3921/2048) ∧ Real.sin (3921/2048) ≤ (9414959619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (141/256) 141 256 (3523801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 140 256 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-2274778961/2500000000) ≤ Real.cos (2779/1024) ∧ Real.cos (2779/1024) ≤ (-9099115843/10000000000)) ∧ ((1037005631/2500000000) ≤ Real.sin (2779/1024) ∧ Real.sin (2779/1024) ≤ (165920901/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (141/256) 141 256 (1707297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 140 256 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-4733226949/5000000000) ≤ Real.cos (3553/1024) ∧ Real.cos (3553/1024) ≤ (-9466453897/10000000000)) ∧ ((-3222770641/10000000000) ≤ Real.sin (3553/1024) ∧ Real.sin (3553/1024) ≤ (-40284633/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (141/256) 141 256 (3314409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 140 256 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-2507697113/5000000000) ≤ Real.cos (8575/2048) ∧ Real.cos (8575/2048) ≤ (-200615769/400000000)) ∧ ((-8651347917/10000000000) ≤ Real.sin (8575/2048) ∧ Real.sin (8575/2048) ≤ (-2162836979/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (141/256) 141 256 (1611041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 140 256 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((780552533/5000000000) ≤ Real.cos (2493/512) ∧ Real.cos (2493/512) ≤ (1561105067/10000000000)) ∧ ((-4938697981/5000000000) ≤ Real.sin (2493/512) ∧ Real.sin (2493/512) ≤ (-9877395961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (141/256) 141 256 (3136649/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 140 256 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((7223138189/10000000000) ≤ Real.cos (1413/256) ∧ Real.cos (1413/256) ≤ (722313819/1000000000)) ∧ ((-3457827161/5000000000) ≤ Real.sin (1413/256) ∧ Real.sin (1413/256) ≤ (-6915654321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (141/256) 141 256 (1528651/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((22:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1547223/8388608) :=
  rpow_hi 22 (by norm_num) (35/64) 140 256 (1547223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((4949623669/5000000000) ≤ Real.cos (12577/2048) ∧ Real.cos (12577/2048) ≤ (9899247339/10000000000)) ∧ ((-1415945669/10000000000) ≤ Real.sin (12577/2048) ∧ Real.sin (12577/2048) ≤ (-353986417/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (141/256) 141 256 (1491679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((23:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (94379/524288) :=
  rpow_hi 23 (by norm_num) (35/64) 140 256 (94379/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((4496485459/5000000000) ≤ Real.cos (927/2048) ∧ Real.cos (927/2048) ≤ (8992970919/10000000000)) ∧ ((4373382451/10000000000) ≤ Real.sin (927/2048) ∧ Real.sin (927/2048) ≤ (1093345613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (141/256) 141 256 (1457119/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((24:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2950647/16777216) :=
  rpow_hi 24 (by norm_num) (35/64) 140 256 (2950647/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((1040867487/2000000000) ≤ Real.cos (131/128) ∧ Real.cos (131/128) ≤ (1301084359/2500000000)) ∧ ((33355549/39062500) ≤ Real.sin (131/128) ∧ Real.sin (131/128) ≤ (1707804109/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (141/256) 141 256 (1424723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((25:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2885505/16777216) :=
  rpow_hi 25 (by norm_num) (35/64) 140 256 (2885505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-1226271/1250000000) ≤ Real.cos (3219/2048) ∧ Real.cos (3219/2048) ≤ (-9810167/10000000000)) ∧ ((2499998797/2500000000) ≤ Real.sin (3219/2048) ∧ Real.sin (3219/2048) ≤ (9999995189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (141/256) 141 256 (348569/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((26:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2824273/16777216) :=
  rpow_hi 26 (by norm_num) (35/64) 140 256 (2824273/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-2410058393/2500000000) ≤ Real.cos (6985/2048) ∧ Real.cos (6985/2048) ≤ (-9640233571/10000000000)) ∧ ((-2658175443/10000000000) ≤ Real.sin (6985/2048) ∧ Real.sin (6985/2048) ≤ (-1329087721/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-588437791/625000000) ≤ Real.cos (2865/1024) ∧ Real.cos (2865/1024) ≤ (-1883000931/2000000000)) ∧ ((842529203/2500000000) ≤ Real.sin (2865/1024) ∧ Real.sin (2865/1024) ≤ (3370116813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((429345599/500000000) ≤ Real.cos (551/1024) ∧ Real.cos (551/1024) ≤ (8586911981/10000000000)) ∧ ((1281233357/2500000000) ≤ Real.sin (551/1024) ∧ Real.sin (551/1024) ≤ (5124933429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-271642843/312500000) ≤ Real.cos (7493/2048) ∧ Real.cos (7493/2048) ≤ (-347702839/400000000)) ∧ ((-2471801461/5000000000) ≤ Real.sin (7493/2048) ∧ Real.sin (7493/2048) ≤ (-4943602921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((9972120571/10000000000) ≤ Real.cos (12715/2048) ∧ Real.cos (12715/2048) ≤ (2493030143/2500000000)) ∧ ((-186549477/2500000000) ≤ Real.sin (12715/2048) ∧ Real.sin (12715/2048) ≤ (-746197907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-976805427/2000000000) ≤ Real.cos (2131/1024) ∧ Real.cos (2131/1024) ≤ (-2442013567/5000000000)) ∧ ((8726183527/10000000000) ≤ Real.sin (2131/1024) ∧ Real.sin (2131/1024) ≤ (1090772941/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-6915686497/10000000000) ≤ Real.cos (8087/2048) ∧ Real.cos (8087/2048) ≤ (-216115203/312500000)) ∧ ((-902888423/1250000000) ≤ Real.sin (8087/2048) ∧ Real.sin (8087/2048) ≤ (-7223107383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((7728462533/10000000000) ≤ Real.cos (2865/512) ∧ Real.cos (2865/512) ≤ (3864231267/5000000000)) ∧ ((-6345933097/10000000000) ≤ Real.sin (2865/512) ∧ Real.sin (2865/512) ≤ (-793241637/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((141317423/200000000) ≤ Real.cos (805/1024) ∧ Real.cos (805/1024) ≤ (7065871151/10000000000)) ∧ ((442266291/625000000) ≤ Real.sin (805/1024) ∧ Real.sin (805/1024) ≤ (7076260657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-1303187467/2500000000) ≤ Real.cos (1085/512) ∧ Real.cos (1085/512) ≤ (-5212749867/10000000000)) ∧ ((8533887673/10000000000) ≤ Real.sin (1085/512) ∧ Real.sin (1085/512) ≤ (4266943837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-9811744059/10000000000) ≤ Real.cos (427/128) ∧ Real.cos (427/128) ≤ (-4905872029/5000000000)) ∧ ((-965618783/5000000000) ≤ Real.sin (427/128) ∧ Real.sin (427/128) ≤ (-386247513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-2540086269/10000000000) ≤ Real.cos (9125/2048) ∧ Real.cos (9125/2048) ≤ (-635021567/2500000000)) ∧ ((-9672019529/10000000000) ≤ Real.sin (9125/2048) ∧ Real.sin (9125/2048) ≤ (-1209002441/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((702788891/1000000000) ≤ Real.cos (11247/2048) ∧ Real.cos (11247/2048) ≤ (7027888911/10000000000)) ∧ ((-7113984641/10000000000) ≤ Real.sin (11247/2048) ∧ Real.sin (11247/2048) ≤ (-11115601/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((2462535571/2500000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (1970028457/2000000000)) ∧ ((215591373/1250000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (344946197/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-9137206349/10000000000) ≤ Real.cos (5577/2048) ∧ Real.cos (5577/2048) ≤ (-2284301587/2500000000)) ∧ ((2031714801/5000000000) ≤ Real.sin (5577/2048) ∧ Real.sin (5577/2048) ≤ (4063429603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-9434530637/10000000000) ≤ Real.cos (3563/1024) ∧ Real.cos (3563/1024) ≤ (-2358632659/2500000000)) ∧ ((-1657530669/5000000000) ≤ Real.sin (3563/1024) ∧ Real.sin (3563/1024) ≤ (-3315061337/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-2465335299/5000000000) ≤ Real.cos (8595/2048) ∧ Real.cos (8595/2048) ≤ (-4930670597/10000000000)) ∧ ((-543744567/625000000) ≤ Real.sin (8595/2048) ∧ Real.sin (8595/2048) ≤ (-8699913071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((1657488039/10000000000) ≤ Real.cos (1249/256) ∧ Real.cos (1249/256) ≤ (41437201/250000000)) ∧ ((-197233601/200000000) ≤ Real.sin (1249/256) ∧ Real.sin (1249/256) ≤ (-9861680049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((7293669691/10000000000) ≤ Real.cos (11325/2048) ∧ Real.cos (11325/2048) ≤ (1823417423/2500000000)) ∧ ((-1710306669/2500000000) ≤ Real.sin (11325/2048) ∧ Real.sin (11325/2048) ≤ (-273649067/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((4956622823/5000000000) ≤ Real.cos (6299/1024) ∧ Real.cos (6299/1024) ≤ (9913245647/10000000000)) ∧ ((-82147941/625000000) ≤ Real.sin (6299/1024) ∧ Real.sin (6299/1024) ≤ (-262873411/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((4472736631/5000000000) ≤ Real.cos (949/2048) ∧ Real.cos (949/2048) ≤ (8945473263/10000000000)) ∧ ((4469732443/10000000000) ≤ Real.sin (949/2048) ∧ Real.sin (949/2048) ≤ (1117433111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((2556155583/5000000000) ≤ Real.cos (1059/1024) ∧ Real.cos (1059/1024) ≤ (5112311167/10000000000)) ∧ ((2148608191/2500000000) ≤ Real.sin (1059/1024) ∧ Real.sin (1059/1024) ≤ (1718886553/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((-5137544627/10000000000) ≤ Real.cos (2161/1024) ∧ Real.cos (2161/1024) ≤ (-2568772313/5000000000)) ∧ ((4289686329/5000000000) ≤ Real.sin (2161/1024) ∧ Real.sin (2161/1024) ≤ (8579372659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (2731185/16777216) ≤ (((27:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (141/256) 141 256 (2731185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((27:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (691645/4194304) :=
  rpow_hi 27 (by norm_num) (35/64) 140 256 (691645/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (1338511/8388608) ≤ (((28:ℕ)):ℝ)^(-((141/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (141/256) 141 256 (1338511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((28:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (678025/4194304) :=
  rpow_hi 28 (by norm_num) (35/64) 140 256 (678025/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (71/128) 142 256 (2753287/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((26:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2788557/16777216) :=
  rpow_hi 26 (by norm_num) (141/256) 141 256 (2788557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (143/256) 143 256 (11391117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 142 256 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((-9378259711/10000000000) ≤ Real.cos (1427/512) ∧ Real.cos (1427/512) ≤ (-937825971/1000000000)) ∧ ((433882271/1250000000) ≤ Real.sin (1427/512) ∧ Real.sin (1427/512) ≤ (3471058169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (143/256) 143 256 (4541223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 142 256 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (143/256) 143 256 (3867077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 142 256 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((-8771096757/10000000000) ≤ Real.cos (1865/512) ∧ Real.cos (1865/512) ≤ (-2192774189/2500000000)) ∧ ((-2401450691/5000000000) ≤ Real.sin (1865/512) ∧ Real.sin (1865/512) ≤ (-4802901381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (143/256) 143 256 (6827779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 142 256 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt192 : ((248936597/250000000) ≤ Real.cos (12679/2048) ∧ Real.cos (12679/2048) ≤ (9957463881/10000000000)) ∧ ((-460682391/5000000000) ≤ Real.sin (12679/2048) ∧ Real.sin (12679/2048) ≤ (-921364781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp193 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (143/256) 143 256 (3083325/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 142 256 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt195 : ((-2358489603/5000000000) ≤ Real.cos (4223/2048) ∧ Real.cos (4223/2048) ≤ (-943395841/2000000000)) ∧ ((8817602121/10000000000) ≤ Real.sin (4223/2048) ∧ Real.sin (4223/2048) ≤ (4408801061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp196 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (143/256) 143 256 (5657873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 142 256 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt198 : ((-7062352031/10000000000) ≤ Real.cos (8045/2048) ∧ Real.cos (8045/2048) ≤ (-706235203/1000000000)) ∧ ((-110621451/156250000) ≤ Real.sin (8045/2048) ∧ Real.sin (8045/2048) ≤ (-7079772863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp199 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (143/256) 143 256 (5251209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 142 256 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt201 : ((3795175519/5000000000) ≤ Real.cos (1427/256) ∧ Real.cos (1427/256) ≤ (7590351039/10000000000)) ∧ ((-1302099399/2000000000) ≤ Real.sin (1427/256) ∧ Real.sin (1427/256) ≤ (-3255248497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp202 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (143/256) 143 256 (4916837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 142 256 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt204 : ((903298869/1250000000) ≤ Real.cos (1563/2048) ∧ Real.cos (1563/2048) ≤ (7226390953/10000000000)) ∧ ((3456127667/5000000000) ≤ Real.sin (1563/2048) ∧ Real.sin (1563/2048) ≤ (1382451067/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp205 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (143/256) 143 256 (4635813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 142 256 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt207 : ((-312943593/625000000) ≤ Real.cos (4291/2048) ∧ Real.cos (4291/2048) ≤ (-5007097487/10000000000)) ∧ ((8656152421/10000000000) ≤ Real.sin (4291/2048) ∧ Real.sin (4291/2048) ≤ (4328076211/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp208 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (143/256) 143 256 (4395459/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 142 256 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt210 : ((-9855964747/10000000000) ≤ Real.cos (3391/1024) ∧ Real.cos (3391/1024) ≤ (-4927982373/5000000000)) ∧ ((-211392663/1250000000) ≤ Real.sin (3391/1024) ∧ Real.sin (3391/1024) ≤ (-1691141303/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp211 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (143/256) 143 256 (2093465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 142 256 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt213 : ((-2784819771/10000000000) ≤ Real.cos (9073/2048) ∧ Real.cos (9073/2048) ≤ (-278481977/1000000000)) ∧ ((-192088291/200000000) ≤ Real.sin (9073/2048) ∧ Real.sin (9073/2048) ≤ (-9604414549/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp214 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (143/256) 143 256 (2001925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 142 256 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt216 : ((6841454097/10000000000) ≤ Real.cos (5597/1024) ∧ Real.cos (5597/1024) ≤ (3420727049/5000000000)) ∧ ((-7293456371/10000000000) ≤ Real.sin (5597/1024) ∧ Real.sin (5597/1024) ≤ (-729345637/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp217 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (143/256) 143 256 (1920745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 142 256 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt219 : ((2473225837/2500000000) ≤ Real.cos (75/512) ∧ Real.cos (75/512) ≤ (9892903349/10000000000)) ∧ ((729805339/5000000000) ≤ Real.sin (75/512) ∧ Real.sin (75/512) ≤ (1459610679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp220 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (143/256) 143 256 (3696259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 142 256 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt222 : ((199434887/400000000) ≤ Real.cos (537/512) ∧ Real.cos (537/512) ≤ (311617011/625000000)) ∧ ((866839539/1000000000) ≤ Real.sin (537/512) ∧ Real.sin (537/512) ≤ (8668395391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp223 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (143/256) 143 256 (3565379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 142 256 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt225 : ((-399372611/1250000000) ≤ Real.cos (3883/2048) ∧ Real.cos (3883/2048) ≤ (-3194980887/10000000000)) ∧ ((9475869201/10000000000) ≤ Real.sin (3883/2048) ∧ Real.sin (3883/2048) ≤ (4737934601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp226 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (143/256) 143 256 (861665/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 142 256 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt228 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp229 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (143/256) 143 256 (3338353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 142 256 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt231 : ((-952758911/1000000000) ≤ Real.cos (3533/1024) ∧ Real.cos (3533/1024) ≤ (-9527589109/10000000000)) ∧ ((-3037276043/10000000000) ≤ Real.sin (3533/1024) ∧ Real.sin (3533/1024) ≤ (-1518638021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp232 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (143/256) 143 256 (809759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 142 256 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt234 : ((-2593786791/5000000000) ≤ Real.cos (4267/1024) ∧ Real.cos (4267/1024) ≤ (-5187573581/10000000000)) ∧ ((-8549215189/10000000000) ≤ Real.sin (4267/1024) ∧ Real.sin (4267/1024) ≤ (-2137303797/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp235 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (143/256) 143 256 (786887/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((20:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1592301/8388608) :=
  rpow_hi 20 (by norm_num) (71/128) 142 256 (1592301/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt237 : ((170383077/1250000000) ≤ Real.cos (9931/2048) ∧ Real.cos (9931/2048) ≤ (1363064617/10000000000)) ∧ ((-1238333399/1250000000) ≤ Real.sin (9931/2048) ∧ Real.sin (9931/2048) ≤ (-9906667191/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp238 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (143/256) 143 256 (3062923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((21:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (774893/4194304) :=
  rpow_hi 21 (by norm_num) (71/128) 142 256 (774893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt240 : ((3539902161/5000000000) ≤ Real.cos (5631/1024) ∧ Real.cos (5631/1024) ≤ (7079804323/10000000000)) ∧ ((-3531160247/5000000000) ≤ Real.sin (5631/1024) ∧ Real.sin (5631/1024) ≤ (-7062320493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp241 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (143/256) 143 256 (746089/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((22:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1510307/8388608) :=
  rpow_hi 22 (by norm_num) (71/128) 142 256 (1510307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt243 : ((4933669151/5000000000) ≤ Real.cos (6267/1024) ∧ Real.cos (6267/1024) ≤ (9867338303/10000000000)) ∧ ((-324692767/2000000000) ≤ Real.sin (6267/1024) ∧ Real.sin (6267/1024) ≤ (-811731917/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp244 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (143/256) 143 256 (2911165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((23:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1473523/8388608) :=
  rpow_hi 23 (by norm_num) (71/128) 142 256 (1473523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (143/256) 143 256 (2842773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((24:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2878289/16777216) :=
  rpow_hi 24 (by norm_num) (71/128) 142 256 (2878289/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 144 256 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((2:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (5695561/8388608) :=
  rpow_hi 2 (by norm_num) (143/256) 143 256 (5695561/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 144 256 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (((3:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (9082451/16777216) :=
  rpow_hi 3 (by norm_num) (143/256) 143 256 (9082451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 144 256 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((4:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (7734159/16777216) :=
  rpow_hi 4 (by norm_num) (143/256) 143 256 (7734159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 144 256 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((5:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (853473/2097152) :=
  rpow_hi 5 (by norm_num) (143/256) 143 256 (853473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 144 256 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (((6:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (6166655/16777216) :=
  rpow_hi 6 (by norm_num) (143/256) 143 256 (6166655/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 144 256 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((7:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2828939/8388608) :=
  rpow_hi 7 (by norm_num) (143/256) 143 256 (2828939/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 144 256 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((8:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2625607/8388608) :=
  rpow_hi 8 (by norm_num) (143/256) 143 256 (2625607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 144 256 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((9:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2458421/8388608) :=
  rpow_hi 9 (by norm_num) (143/256) 143 256 (2458421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 144 256 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((10:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2317909/8388608) :=
  rpow_hi 10 (by norm_num) (143/256) 143 256 (2317909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 144 256 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((11:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (549433/2097152) :=
  rpow_hi 11 (by norm_num) (143/256) 143 256 (549433/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 144 256 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((12:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4186935/16777216) :=
  rpow_hi 12 (by norm_num) (143/256) 143 256 (4186935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 144 256 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (((13:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4003855/16777216) :=
  rpow_hi 13 (by norm_num) (143/256) 143 256 (4003855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 144 256 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (((14:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3841495/16777216) :=
  rpow_hi 14 (by norm_num) (143/256) 143 256 (3841495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 144 256 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (((15:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (462033/2097152) :=
  rpow_hi 15 (by norm_num) (143/256) 143 256 (462033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 144 256 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (((16:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (445673/2097152) :=
  rpow_hi 16 (by norm_num) (143/256) 143 256 (445673/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 144 256 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (((17:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3446665/16777216) :=
  rpow_hi 17 (by norm_num) (143/256) 143 256 (3446665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 144 256 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (((18:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1669179/8388608) :=
  rpow_hi 18 (by norm_num) (143/256) 143 256 (1669179/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 144 256 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (((19:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3239041/16777216) :=
  rpow_hi 19 (by norm_num) (143/256) 143 256 (3239041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 144 256 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (((20:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3147553/16777216) :=
  rpow_hi 20 (by norm_num) (143/256) 143 256 (3147553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (9/16) 144 256 (3026713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((21:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (191433/1048576) :=
  rpow_hi 21 (by norm_num) (143/256) 143 256 (191433/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 22 (by norm_num) (9/16) 144 256 (1474269/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (((22:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2984361/16777216) :=
  rpow_hi 22 (by norm_num) (143/256) 143 256 (2984361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 23 (by norm_num) (9/16) 144 256 (2875727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (((23:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1455585/8388608) :=
  rpow_hi 23 (by norm_num) (143/256) 143 256 (1455585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (143/256) 143 256 (2778683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (((25:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2813847/16777216) :=
  rpow_hi 25 (by norm_num) (71/128) 142 256 (2813847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3295631561/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6568560969/10000000000) := imul_px (-3295631561/5000000000) (-6568560969/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-448669509/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-442962577/2500000000) := imul_px (-448669509/2500000000) (-442962577/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1704368439/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3431439031/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-448669509/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-442962577/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5130854249/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2550786993/5000000000) := imul_px (-5130854249/10000000000) (-2550786993/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (929877941/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1887767083/10000000000) := imul_nn (929877941/5000000000) (1887767083/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1722117371/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-334026991/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (32538923/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4636671/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3996356571/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2014550491/5000000000) := imul_nn (3996356571/10000000000) (2014550491/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2328958921/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (472098333/2000000000) := imul_nn (2328958921/10000000000) (472098333/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2842799/12500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2358966027/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2394036767/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (61910211/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3609637417/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-446983071/1250000000) := imul_px (-3609637417/10000000000) (-446983071/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-2008845531/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-197617009/1000000000) := imul_px (-2008845531/10000000000) (-197617009/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1335398217/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1216898541/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (96297809/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10004767/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (18433139/50000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3714497793/10000000000) := imul_nn (18433139/50000000) (3714497793/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-10405389/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-308218311/10000000000) := imul_px (-10405389/312500000) (-308218311/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2351229583/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (624399813/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (13054697/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (192020039/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-82201667/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1612124027/10000000000) := imul_px (-82201667/500000000) (-1612124027/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (745191317/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1507086181/5000000000) := imul_nn (745191317/2500000000) (1507086181/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (707196243/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (35419009/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (379123007/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3206192401/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2239405743/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2205090677/10000000000) := imul_px (-2239405743/10000000000) (-2205090677/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-568892807/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2241222337/10000000000) := imul_px (-568892807/2500000000) (-2241222337/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-3064419/20000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-329903863/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (189353207/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (60310629/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2250348763/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2284532153/10000000000) := imul_nn (2250348763/10000000000) (2284532153/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1933154561/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-949646793/5000000000) := imul_px (-1933154561/10000000000) (-949646793/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (718139263/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (964916701/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1175741733/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-467161761/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (996089423/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2025324473/10000000000) := imul_nn (996089423/5000000000) (2025324473/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (967587347/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (984123491/5000000000) := imul_nn (967587347/5000000000) (984123491/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2710318109/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1495120587/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (759432961/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (51696173/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1364213737/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-166561037/1250000000) := imul_px (-1364213737/10000000000) (-166561037/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (227313769/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (115292161/500000000) := imul_nn (227313769/1000000000) (115292161/500000000) hp11 hs11 (by norm_num)
  have hS11 : (336526093/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (828876439/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3032570651/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (83494167/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1253187109/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1239153957/5000000000) := imul_px (-1253187109/5000000000) (-1239153957/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-28791099/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-217443273/5000000000) := imul_px (-28791099/625000000) (-217443273/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-580134923/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-205138759/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2571913067/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1452440067/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-334335953/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-642076271/10000000000) := imul_px (-334335953/5000000000) (-642076271/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1173422919/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2317827713/10000000000) := imul_px (-1173422919/5000000000) (-2317827713/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-228617719/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1462631307/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (225067229/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (587052421/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (24828153/156250000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (202619837/1250000000) := imul_nn (24828153/156250000) (202619837/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1698823953/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1666775793/10000000000) := imul_px (-1698823953/10000000000) (-1666775793/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-5998499/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (158327389/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-368439181/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-269930843/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2197984433/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2224634653/10000000000) := imul_nn (2197984433/10000000000) (2224634653/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (83793327/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (22464583/625000000) := imul_nn (83793327/2500000000) (22464583/625000000) hp15 hs15 (by norm_num)
  have hS15 : (1958044473/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1191481021/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-142322927/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-180072511/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (522949937/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (134382073/1250000000) := imul_nn (522949937/5000000000) (134382073/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (933290039/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1896934829/10000000000) := imul_nn (933290039/5000000000) (1896934829/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (3003944347/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1729009313/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (363998331/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (235328957/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-87369479/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-672538239/10000000000) := imul_px (-87369479/1250000000) (-672538239/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (195884161/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1987243349/10000000000) := imul_nn (195884161/1000000000) (1987243349/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (460997703/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2785480387/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (5247731/19531250) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1581944067/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-73909913/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-909362193/5000000000) := imul_px (-73909913/400000000) (-909362193/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (210939601/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (871199213/10000000000) := imul_nn (210939601/2500000000) (871199213/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (45724069/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (966756001/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (882649169/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4035087347/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-939638073/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-370362771/2000000000) := imul_px (-939638073/5000000000) (-370362771/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-627505267/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-120455689/2000000000) := imul_px (-627505267/10000000000) (-120455689/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2777413/19531250) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-442528927/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2903091409/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1716404451/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-988702789/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-48018839/500000000) := imul_px (-988702789/10000000000) (-48018839/500000000) hp20 hc20 (by norm_num)
  have hi20 : (-41414653/250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1627313153/10000000000) := imul_px (-41414653/250000000) (-1627313153/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-482147649/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-922717317/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1246505289/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1805495749/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (32541103/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (882429/31250000) := imul_nn (32541103/1250000000) (882429/31250000) hp21 hc21 (by norm_num)
  have hi21 : (-231370217/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-365258463/2000000000) := imul_px (-231370217/1250000000) (-365258463/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2150409421/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-781528677/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-604456447/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-10398283/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (640591763/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1309791991/10000000000) := imul_nn (640591763/5000000000) (1309791991/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1280332471/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1251778799/10000000000) := imul_px (-1280332471/10000000000) (-1251778799/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-173845179/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-253265363/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-942394459/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-254515073/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2983363/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (433692473/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1407271/8000000) := imul_nn (433692473/2500000000) (1407271/8000000) hp23 hc23 (by norm_num)
  have hi23 : (-6982721/250000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-257164053/10000000000) := imul_px (-6982721/250000000) (-257164053/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (865543997/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1505823387/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1082048879/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-764869709/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2914243/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1546558189/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1573714871/10000000000) := imul_nn (1546558189/10000000000) (1573714871/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (363139281/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (150371453/2000000000) := imul_nn (363139281/5000000000) (150371453/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (1206051093/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1539769129/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-359454799/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-777882153/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2849451/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46069757883934493093/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184322486359479216037/4096000000000000000) := imul_nn (46069757883934493093/1024000000000000000) (184322486359479216037/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1056645/1048576) (1068155/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (2075/2048) (5755/1048576) (by norm_num) hx25
  have hc25r : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5338190799/10000000000) := cos_encl2 _ (2075/2048) (isub (5244970743/10000000000) (5338190799/10000000000) (imul_nn (5291540921/10000000000) (5291620621/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-23285089/5000000000) (23285089/5000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1064281287/1250000000) := sin_encl2 _ (2075/2048) (iadd (8456037481/10000000000) (1064281287/1250000000) (imul_nn (8485079989/10000000000) (2121301947/2500000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-7260627/2500000000) (7260627/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5244970743/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5338190799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (8456037481/10000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (1064281287/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (21991907/250000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (906641073/10000000000) := imul_nn (21991907/250000000) (906641073/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1418230141/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1446064653/10000000000) := imul_nn (1418230141/10000000000) (1446064653/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1645889233/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3986179331/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-3917811/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (267273/4000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1790666497/10000000000) (-732935049/5000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-273859389/10000000000) (9341341431/10000000000) hT hI25 (by norm_num)
  have e3 := icmul (21991907/10000000) (906641073/400000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (9963690557/5000000000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (15270749079/5000000000) := iadd (9963690557/5000000000) (15270749079/5000000000) (iadd (-1032262943/5000000000) (7875471333/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (46008952951/10000000000) (55727682381/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-75040027/2500000000) (8799771/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (1418230141/400000000) (1446064653/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (1969707371/2000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (5143022241/2500000000) := isub (1969707371/2000000000) (5143022241/2500000000) (isub (2300007659/500000000) (56027842489/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-40728017/1000000000) (-391730843/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (2477812697/1250000000) (20216308649/10000000000) hT hi25 (by norm_num)
  have hY := iadd (9707610703/5000000000) (9912288903/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6147586327/5000000000) (12675045841/10000000000) hT hr25 (by norm_num)
  have v2 := imul_py (-162399839/2500000000) (-631555609/10000000000) hM hi25 (by norm_num)
  have hYI := isub (12926728263/10000000000) (13324645197/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-97847928077/500000000) (-1955998059659/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7097659111/5000000000) (15290870667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-88712950503/5000000000) (-2150806371/125000000) hw hr25 (by norm_num)
  have g2 := imul_nn (62913213/312500000) (2211158759/10000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-17541267819/1000000000) (-169853350921/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (156091059/1250000000) (1386333139/10000000000) hwi hr25 (by norm_num)
  have g4 := imul_py (-282988860323/10000000000) (-138702770197/5000000000) hw hi25 (by norm_num)
  have hZI := isub (139327134433/5000000000) (142187596731/5000000000) g3 g4 (by norm_num)
  have hPR2 : (9430383283/10000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (20267709619/10000000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2057530909/5000000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (3011328429/2000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9430383283/10000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2057530909/5000000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (141/256) (71/128) (57263/4096) (2849451/16777216) (9430383283/10000000000) (2057530909/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt72.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt72.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3302715943/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6583062509/10000000000) := imul_px (-3302715943/5000000000) (-6583062509/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-905835533/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-111893179/625000000) := imul_px (-905835533/5000000000) (-111893179/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1697284057/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3416937491/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-905835533/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-111893179/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp76 rp77 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1290056183/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-205233311/400000000) := imul_px (-1290056183/2500000000) (-205233311/400000000) hp3 hc3 (by norm_num)
  have hi3 : (1847653309/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (468953971/2500000000) := imul_nn (1847653309/10000000000) (468953971/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-882828309/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-428473821/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (35982243/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4276251/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4007228937/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2020504491/5000000000) := imul_nn (4007228937/10000000000) (2020504491/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1179293301/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2391743531/10000000000) := imul_nn (1179293301/5000000000) (2391743531/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2241572319/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1163556849/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (478913769/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2477268551/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp82 rp83 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3621465523/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3587710187/10000000000) := imul_px (-3621465523/10000000000) (-3587710187/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-255086663/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-200823219/1000000000) := imul_px (-255086663/1250000000) (-200823219/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-344973301/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1260596489/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (353875541/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (469036361/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp85 rp86 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt84.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3714422529/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1871170263/5000000000) := imul_nn (3714422529/10000000000) (1871170263/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-313228273/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-144391747/5000000000) := imul_px (-313228273/10000000000) (-144391747/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (93381173/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2481744037/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10161817/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (180252867/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt87.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt87.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1675680043/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1643599263/10000000000) := imul_px (-1675680043/10000000000) (-1643599263/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (59861083/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (756669653/2500000000) := imul_nn (59861083/200000000) (756669653/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (329424641/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (419072387/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1516850709/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3206931479/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt90.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt90.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1121001767/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1103754733/5000000000) := imul_px (-1121001767/5000000000) (-1103754733/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1154678433/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-454959477/2000000000) := imul_px (-1154678433/5000000000) (-454959477/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-395788563/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-342341173/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (90543069/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (466067047/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp94 rp95 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (570734831/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2317347569/10000000000) := imul_nn (570734831/2500000000) (2317347569/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1934085361/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-95002057/500000000) := imul_px (-1934085361/10000000000) (-95002057/500000000) hp9 hs9 (by norm_num)
  have hS9 : (43736567/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (947982877/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1209740809/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-483953523/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp97 rp98 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt96.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (498853877/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2029432209/10000000000) := imul_nn (498853877/2500000000) (2029432209/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1967143003/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (12507073/62500000) := imul_nn (1967143003/10000000000) (12507073/62500000) hp10 hs10 (by norm_num)
  have hS10 : (134760029/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1488707543/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (378701097/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (516612317/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp100 rp101 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-69808757/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1364176323/10000000000) := imul_px (-69808757/500000000) (-1364176323/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (456631967/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (579039987/2500000000) := imul_nn (456631967/2000000000) (579039987/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (8118909/62500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1613238763/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3040562029/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1674692291/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp103 rp104 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt102.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-631750103/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1249312411/5000000000) := imul_px (-631750103/2500000000) (-1249312411/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-485830519/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-460194599/10000000000) := imul_px (-485830519/10000000000) (-460194599/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-306993743/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-885386059/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (255473151/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2889189983/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt105.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt105.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt105.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt105.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-26233191/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-628962859/10000000000) := imul_px (-26233191/400000000) (-628962859/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2375854931/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2346615893/10000000000) := imul_px (-2375854931/10000000000) (-2346615893/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1883804747/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-757174459/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (178876579/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (54257409/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp109 rp110 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt108.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt108.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt108.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt108.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (324097991/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (165249131/1000000000) := imul_nn (324097991/2000000000) (165249131/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-212744203/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-208735659/1250000000) := imul_px (-212744203/1250000000) (-208735659/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-32914349/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (17267799/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-304615409/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-563655591/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp112 rp113 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1109082617/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2245146399/10000000000) := imul_nn (1109082617/5000000000) (2245146399/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (358579473/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (382667067/10000000000) := imul_nn (358579473/10000000000) (382667067/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (977425221/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2383288791/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-291124393/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-148928823/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt114.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt114.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt114.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt114.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1039825673/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1068838659/10000000000) := imul_nn (1039825673/10000000000) (1068838659/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (379379651/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (192732379/1000000000) := imul_nn (379379651/2000000000) (192732379/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (598935223/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (69042549/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (732400683/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (47307187/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp118 rp119 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt117.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt117.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt117.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt117.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-725161527/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-698550247/10000000000) := imul_px (-725161527/10000000000) (-698550247/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1974115397/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2002849971/10000000000) := imul_nn (1974115397/10000000000) (2002849971/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (567378647/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2753577203/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (33831451/125000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1592764823/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp121 rp122 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt120.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt120.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt120.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt120.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-469287291/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-230964113/1250000000) := imul_px (-469287291/2500000000) (-230964113/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (33403023/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (863063061/10000000000) := imul_nn (33403023/400000000) (863063061/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (24522839/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (905864299/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (708318331/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4048592707/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp124 rp125 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt123.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt123.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt123.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt123.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-947472859/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1866979309/10000000000) := imul_px (-947472859/5000000000) (-1866979309/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-326677153/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-78431757/1250000000) := imul_px (-326677153/5000000000) (-78431757/1250000000) hp19 hs19 (by norm_num)
  have hS19 : (-751290147/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-96111501/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2888237349/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3421138651/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp127 rp128 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt126.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt126.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt126.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt126.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-196631091/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-19093899/200000000) := imul_px (-196631091/2000000000) (-19093899/200000000) hp20 hc20 (by norm_num)
  have hi20 : (-1686048627/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1656548639/10000000000) := imul_px (-1686048627/10000000000) (-1656548639/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2485735749/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-47895249/250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (601094361/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (441147503/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp130 rp131 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt129.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt129.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt129.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt129.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (17646781/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (9530577/312500000) := imul_nn (17646781/625000000) (9530577/312500000) hp21 hc21 (by norm_num)
  have hi21 : (-935141783/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1845139051/10000000000) := imul_px (-935141783/5000000000) (-1845139051/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2203387253/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-201353937/1250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-167023711/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-80549039/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp133 rp134 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt132.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt132.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt132.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt132.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1309722001/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (334716907/2500000000) := imul_nn (1309722001/10000000000) (334716907/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1282448067/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1253399883/10000000000) := imul_px (-1282448067/10000000000) (-1253399883/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-223416313/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-67990967/2500000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1950542911/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-666974461/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp136 rp137 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt135.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt135.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt135.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt135.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (879470169/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (445838723/2500000000) := imul_nn (879470169/5000000000) (445838723/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-264363977/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-121211827/5000000000) := imul_px (-264363977/10000000000) (-121211827/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (432637543/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (94461939/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-276863361/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-49261643/312500000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2950647/16777216) := rpow_mid 24 (by norm_num) rp139 rp140 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt138.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt138.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt138.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt138.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1557929423/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1585811407/10000000000) := imul_nn (1557929423/10000000000) (1585811407/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (187782561/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (777787433/10000000000) := imul_nn (187782561/2500000000) (777787433/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2423204509/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3097202431/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-365944161/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-798585143/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2885505/16777216) := rpow_mid 25 (by norm_num) rp142 rp143 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt141.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt141.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt141.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt141.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (87592867/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (112894497/1250000000) := imul_nn (87592867/1000000000) (112894497/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (1445393479/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (46048033/312500000) := imul_nn (1445393479/10000000000) (46048033/312500000) hp25 hs25 (by norm_num)
  have hS25 : (3299133179/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4000358407/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-3676633/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (674951913/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2824273/16777216) := rpow_mid 26 (by norm_num) rp145 rp146 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt144.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt144.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt144.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt144.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-5535199/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (7767541/10000000000) := imul_px (-5535199/5000000000) (7767541/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1662070573/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (21042579/125000000) := imul_nn (1662070573/10000000000) (21042579/125000000) hp26 hs26 (by norm_num)
  have hS26 : (3288062781/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1002031487/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (102730463/625000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2358358233/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1816182071/10000000000) (-369264863/2500000000) hM hS26 (by norm_num)
  have e2 := imul_nn (22979119151/10000000000) (8244537679/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (-71957587/2500000000) (100978033/5000000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (5218776683/2500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (3170304733/1000000000) := iadd (5218776683/2500000000) (3170304733/1000000000) (iadd (529073427/250000000) (492204551/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2872991013/625000000) (1751490981/312500000) hT hS26 (by norm_num)
  have f2 := imul_py (-42745243/400000000) (-369187601/5000000000) hM hI26 (by norm_num)
  have f3 := icmul (21606917449/5000000000) (273553527/62500000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (293766709/1000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (13902507569/10000000000) := isub (293766709/1000000000) (13902507569/10000000000) (isub (4670623141/1000000000) (57116342467/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-879917/2500000000) (200651/400000000) hM hr26 (by norm_num)
  have u2 := imul_nn (23236119927/10000000000) (23539946799/10000000000) hT hi26 (by norm_num)
  have hY := iadd (23232600259/10000000000) (11772481537/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-77401569/5000000000) (108617569/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-762793489/10000000000) (-149326653/2000000000) hM hi26 (by norm_num)
  have hYI := isub (591830127/10000000000) (435705529/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391576837093/2000000000) (-489230866581/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (13106460571/10000000000) (1775251627/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (-1520794569/10000000000) (1083727859/5000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2178386243/10000000000) (2390775847/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (328795837/5000000000) (911646313/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7861097/5000000000) (689467/625000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-82397865291/2500000000) (-325254490699/10000000000) hw hi26 (by norm_num)
  have hZI := isub (65047753701/2000000000) (82400623159/2500000000) g3 g4 (by norm_num)
  have hPR2 : (455236643/500000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (10050678459/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3544393511/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (229109543/156250000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (455236643/500000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3544393511/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (35/64) (141/256) (114553/8192) (2824273/16777216) (455236643/500000000) (3544393511/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (141/256)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-115/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5726485/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt147.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt147.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-825115459/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1315747573/2000000000) := imul_px (-825115459/1250000000) (-1315747573/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1827397299/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-903375699/5000000000) := imul_px (-1827397299/10000000000) (-903375699/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (424884541/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (684252427/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1827397299/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-903375699/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9160735/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp76 rp77 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt148.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt148.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt148.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt148.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5166369541/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5137354409/10000000000) := imul_px (-5166369541/10000000000) (-5137354409/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1830546707/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (928862357/5000000000) := imul_nn (1830546707/10000000000) (928862357/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1767293213/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-858046137/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (98419/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (12743329/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7818373/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt149.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt149.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt149.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt149.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3995929521/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4029017631/10000000000) := imul_nn (3995929521/10000000000) (4029017631/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (95151637/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (482155547/2000000000) := imul_nn (95151637/400000000) (482155547/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (557159077/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2312925357/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2381940333/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2461751051/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1728543/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp82 rp83 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt150.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt150.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt150.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt150.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-902605499/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-447112891/1250000000) := imul_px (-902605499/2500000000) (-447112891/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-2059814661/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2027771887/10000000000) := imul_px (-2059814661/10000000000) (-2027771887/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-172723211/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1263977771/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (40265709/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (108494791/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3126789/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp85 rp86 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt151.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt151.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt151.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt151.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1858095323/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1871985589/5000000000) := imul_nn (1858095323/5000000000) (1871985589/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-72796119/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-26712449/1000000000) := imul_px (-72796119/2500000000) (-26712449/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1167202479/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2479993407/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (7735299/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (83427337/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (179517/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp88 rp89 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt152.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt152.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt152.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt152.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-423747057/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-207804471/1250000000) := imul_px (-423747057/2500000000) (-207804471/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1491163603/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (754053979/2500000000) := imul_nn (1491163603/5000000000) (754053979/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (63941673/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (817557639/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1506634201/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (318307059/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5337215/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt153.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt153.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt153.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt153.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-139139637/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-438367759/2000000000) := imul_px (-139139637/625000000) (-438367759/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1162239149/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1144992061/5000000000) := imul_px (-1162239149/5000000000) (-1144992061/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-793408731/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-343570289/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (86098763/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (223271617/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5001967/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp94 rp95 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt154.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt154.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1148539169/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2331165167/10000000000) := imul_nn (1148539169/5000000000) (2331165167/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1916978011/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1883352323/10000000000) := imul_px (-1916978011/10000000000) (-1883352323/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (177565219/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (956884011/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1228187907/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-198053171/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4719961/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp97 rp98 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt155.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1980238439/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (125842739/625000000) := imul_nn (1980238439/10000000000) (125842739/625000000) hp10 hc10 (by norm_num)
  have hi10 : (247896559/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2016421873/10000000000) := imul_nn (247896559/1250000000) (2016421873/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (538099863/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (594073567/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (150996913/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (513078009/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4478577/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp100 rp101 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-35348231/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-691133771/5000000000) := imul_px (-35348231/250000000) (-691133771/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2272411363/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2305204089/10000000000) := imul_nn (2272411363/10000000000) (2305204089/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (51062803/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1588100293/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (378424491/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3331360107/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4269007/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp103 rp104 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt157.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt157.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt157.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt157.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1261512683/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1247288057/5000000000) := imul_px (-1261512683/5000000000) (-1247288057/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-506600313/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-60138331/1250000000) := imul_px (-506600313/10000000000) (-60138331/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1246455291/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-906475821/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (504159123/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2850253459/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4084891/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp106 rp107 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt158.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1588321/25000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-303956343/5000000000) := imul_px (-1588321/25000000) (-303956343/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2381440347/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1176068819/5000000000) := imul_px (-2381440347/10000000000) (-1176068819/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1881783691/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1514388507/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (34838817/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (498115821/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1960757/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp109 rp110 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt159.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt159.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt159.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt159.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (408845871/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (833552029/5000000000) := imul_nn (408845871/2500000000) (833552029/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1687347371/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1655595723/10000000000) := imul_px (-1687347371/10000000000) (-1655595723/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-246400207/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (152715551/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1547992103/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-578739951/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (943823/4194304) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp112 rp113 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt160.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt160.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt160.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt160.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2214735799/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2189346/9765625) := imul_nn (2214735799/10000000000) (2189346/9765625) hp15 hc15 (by norm_num)
  have hi15 : (75600277/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (100611227/2500000000) := imul_nn (75600277/2000000000) (100611227/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (246041949/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (478921171/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-584995359/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-377517497/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3643451/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp115 rp116 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt161.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt161.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt161.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt161.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (204365349/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (262817983/2500000000) := imul_nn (204365349/2000000000) (262817983/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (476620189/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1937137793/10000000000) := imul_nn (476620189/2500000000) (1937137793/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2990162337/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3445877787/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (368245019/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1182102799/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3523801/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp118 rp119 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt162.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt162.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt162.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt162.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-46477447/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-358452861/5000000000) := imul_px (-46477447/625000000) (-358452861/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1967380601/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (499051869/2500000000) := imul_nn (1967380601/10000000000) (499051869/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (449304637/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (545794413/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2703870639/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (127132411/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1707297/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp121 rp122 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt163.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt163.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt163.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt163.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-942415919/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-463905493/2500000000) := imul_px (-942415919/5000000000) (-463905493/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (817980643/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (845527999/10000000000) := imul_nn (817980643/10000000000) (845527999/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (361691347/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (873350093/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1760925641/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2011919137/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3314409/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp124 rp125 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-377739489/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-372108497/2000000000) := imul_px (-377739489/2000000000) (-372108497/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-167970329/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-645603349/10000000000) := imul_px (-167970329/2500000000) (-645603349/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-763503049/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-123399049/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1424984983/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (135129397/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1611041/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp127 rp128 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt165.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt165.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt165.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt165.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-241639691/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-14664949/156250000) := imul_px (-241639691/2500000000) (-14664949/156250000) hp20 hc20 (by norm_num)
  have hi20 : (-1695297907/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1666061747/10000000000) := imul_px (-1695297907/10000000000) (-1666061747/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1246782431/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-240718641/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1154672059/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (856086589/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3136649/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp130 rp131 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt166.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt166.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt166.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt166.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (300351361/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (323230441/10000000000) := imul_nn (300351361/10000000000) (323230441/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-29178273/156250000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-92105129/500000000) := imul_px (-29178273/156250000) (-92105129/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-2193213501/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1602518687/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-712737413/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-64964701/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1528651/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1547223/8388608) := rpow_mid 22 (by norm_num) rp133 rp134 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt167.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt167.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt167.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt167.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1322562511/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (337972153/2500000000) := imul_nn (1322562511/10000000000) (337972153/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-1268876297/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1239682689/10000000000) := imul_px (-1268876297/10000000000) (-1239682689/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-87065099/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-10025203/400000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-198161371/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1369612091/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1491679/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (94379/524288) := rpow_mid 23 (by norm_num) rp136 rp137 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt168.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt168.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt168.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt168.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (352309049/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1785758379/10000000000) := imul_nn (352309049/2000000000) (1785758379/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-12297359/500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-5612269/250000000) := imul_px (-12297359/500000000) (-5612269/250000000) hp23 hs23 (by norm_num)
  have hS23 : (178178851/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (95945519/625000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-222756089/1000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1594102851/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1457119/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2950647/16777216) := rpow_mid 24 (by norm_num) rp139 rp140 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt169.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt169.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt169.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt169.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1549710513/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1577427407/10000000000) := imul_nn (1549710513/10000000000) (1577427407/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (384077447/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (397220539/5000000000) := imul_nn (384077447/5000000000) (397220539/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (76268899/312500000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3112555711/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-364851499/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-799661773/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1424723/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2885505/16777216) := rpow_mid 25 (by norm_num) rp142 rp143 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt170.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt170.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt170.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt170.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (430221491/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (887183403/10000000000) := imul_nn (430221491/5000000000) (887183403/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (363751843/2500000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (370715767/2500000000) := imul_nn (363751843/2500000000) (370715767/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (13204191/40000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (1999869557/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-137457/312500000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (136640259/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (348569/2097152) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2824273/16777216) := rpow_mid 26 (by norm_num) rp145 rp146 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt171.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt171.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt171.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt171.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-14573129/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-2547903/2500000000) := imul_px (-14573129/5000000000) (-2547903/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (1661857373/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (420848139/2500000000) := imul_nn (1661857373/10000000000) (420848139/2500000000) hp26 hs26 (by norm_num)
  have hS26 : (817975373/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1994773751/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1657458749/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2366593851/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2731185/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (691645/4194304) := rpow_mid 27 (by norm_num) rp173 rp174 h1 h2
  have hx27r : (47193500063910705919/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (18881849405343956941/409600000000000000) := imul_nn (47193500063910705919/1024000000000000000) (18881849405343956941/409600000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2206965/1048576) (2218763/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (2161/1024) (5899/1048576) (by norm_num) hx27
  have hc27r : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5089198137/10000000000) := cos_encl2 _ (2161/1024) (isub (-5185809817/10000000000) (-5089198137/10000000000) (imul_py (-5137544627/10000000000) (-5137463327/10000000000) pt172.1 hd27.1 (by norm_num)) (imul_px (-4826519/1000000000) (4826519/1000000000) pt172.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (67252149/78125000) := sin_encl2 _ (2161/1024) (iadd (8550334481/10000000000) (67252149/78125000) (imul_nn (4289618447/5000000000) (8579372659/10000000000) pt172.2 hd27.1 (by norm_num)) (imul_nx (-28902413/10000000000) (28902413/10000000000) pt172.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5185809817/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-5089198137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (8550334481/10000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (67252149/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-855145319/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-20711931/250000000) := imul_px (-855145319/10000000000) (-20711931/250000000) hp27 hc27 (by norm_num)
  have hi27 : (278384033/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (354878331/2500000000) := imul_nn (278384033/2000000000) (354878331/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (2416756173/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1580535131/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (1524689457/5000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (151444287/400000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (1338511/8388608) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (678025/4194304) := rpow_mid 28 (by norm_num) rp176 rp177 h1 h2
  have hx28r : (190857011626995888337/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2386274954849862477/51200000000000000) := imul_nn (190857011626995888337/4096000000000000000) (2386274954849862477/51200000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (685149/262144) (688035/262144) hx28r (by norm_num)
  have hd28 := dtrig _ (1341/512) (1443/262144) (by norm_num) hx28
  have hc28r : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159595607/2500000000) := cos_encl2 _ (1341/512) (isub (-4346725217/5000000000) (-2159595607/2500000000) (imul_py (-4332991039/5000000000) (-270807837/312500000) pt175.1 hd28.1 (by norm_num)) (imul_px (-6867089/2500000000) (6867089/2500000000) pt175.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5037768431/10000000000) := sin_encl2 _ (1341/512) (iadd (1235571789/2500000000) (5037768431/10000000000) (imul_nn (623748749/1250000000) (998013119/2000000000) pt175.2 hd28.1 (by norm_num)) (imul_nx (-11925709/2500000000) (11925709/2500000000) pt175.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4346725217/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2159595607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (1235571789/2500000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (5037768431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-56213157/400000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1378365743/10000000000) := imul_px (-56213157/400000000) (-1378365743/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (157721179/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (162874839/2000000000) := imul_nn (157721179/2000000000) (162874839/2000000000) hp28 hs28 (by norm_num)
  have hS28 : (63214203/625000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1782704519/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3837984809/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (460048137/1000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-403893993/5000000000) (-113588021/2500000000) hM hS28 (by norm_num)
  have e2 := imul_nn (10733707857/2000000000) (64346088303/10000000000) hT hI28 (by norm_num)
  have e3 := icmul (-393492099/100000000) (-9648560201/2500000000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (13511541399/10000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (5059499083/2000000000) := iadd (13511541399/10000000000) (5059499083/2000000000) (iadd (52860751299/10000000000) (63891736219/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (55247319/39062500) (12467180407/5000000000) hT hS28 (by norm_num)
  have f2 := imul_py (-2084593121/10000000000) (-862047369/5000000000) hM hI28 (by norm_num)
  have f3 := icmul (1104048253/500000000) (1140123873/500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-3467534529/5000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (39503911/80000000) := isub (-3467534529/5000000000) (39503911/80000000) (isub (7933704201/5000000000) (5403790787/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (141/256) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (77398467/1250000000) (63678967/1000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (2205497341/2000000000) (711906397/625000000) hT hi28 (by norm_num)
  have hY := iadd (11646674441/10000000000) (6013646011/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3931215533/2000000000) (-9637202817/5000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-92253327/2500000000) (-177128277/5000000000) hM hi28 (by norm_num)
  have hYI := isub (-19301821111/10000000000) (-9452696163/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124786377/500000000) (-2456665039/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-979403029681/5000000000) (-1957845122963/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3277387619/2500000000) (14205360413/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (269862664759/10000000000) (275276681369/10000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (516913439/5000000000) (144605987/1250000000) hwi hi28 (by norm_num)
  have hZ := iadd (270896491637/10000000000) (55286705853/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-499080097/2500000000) (-225871941/1250000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-19940013847/1250000000) (-77198410273/5000000000) hw hi28 (by norm_num)
  have hZI := isub (76200250079/5000000000) (9857070953/625000000) g3 g4 (by norm_num)
  have hPR2 : (4152067473/5000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (20296877033/10000000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1485600011/5000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (15058283763/10000000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4152067473/5000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1485600011/5000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (35/64) (141/256) (28645/2048) (678025/4194304) (4152067473/5000000000) (1485600011/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt72.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt72.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6587571263/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3282631193/5000000000) := imul_px (-6587571263/10000000000) (-3282631193/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-361354487/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1785450047/10000000000) := imul_px (-361354487/2000000000) (-1785450047/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3412428737/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1717368807/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-361354487/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1785450047/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2569063481/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5108861579/10000000000) := imul_px (-2569063481/5000000000) (-5108861579/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (459935327/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1867783027/10000000000) := imul_nn (459935327/2500000000) (1867783027/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-69027929/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-334824793/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (32968873/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4116649/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3985587961/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2009592607/5000000000) := imul_nn (3985587961/10000000000) (2009592607/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (586462273/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2378826743/10000000000) := imul_nn (586462273/2500000000) (2378826743/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (282486217/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2345061249/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (475763593/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2461159723/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3598769497/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3565225549/10000000000) := imul_px (-3598769497/10000000000) (-3565225549/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2027904109/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-997823171/5000000000) := imul_px (-2027904109/10000000000) (-997823171/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1338879761/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-12201643/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5483029/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (465513381/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt84.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (92212901/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3716238951/10000000000) := imul_nn (92212901/250000000) (3716238951/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-31104361/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-143384677/5000000000) := imul_px (-31104361/1000000000) (-143384677/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2349636279/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2496074651/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19935123/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (178744027/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt87.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt87.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-332598221/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-407788317/2500000000) := imul_px (-332598221/2000000000) (-407788317/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2970389539/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1501879679/5000000000) := imul_nn (2970389539/10000000000) (1501879679/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (343322587/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (864921383/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (602051957/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (636500677/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt90.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt90.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2223866251/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2189650743/10000000000) := imul_px (-2223866251/10000000000) (-2189650743/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-229067471/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2256394303/10000000000) := imul_px (-229067471/1000000000) (-2256394303/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1537221077/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-16559117/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28783403/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (463054541/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2263428781/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (459508641/2000000000) := imul_nn (2263428781/10000000000) (459508641/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-239694551/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1883802937/10000000000) := imul_px (-239694551/1250000000) (-1883802937/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (90775963/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (194562769/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1197971333/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-191538771/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt96.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1977548359/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (80450417/400000000) := imul_nn (1977548359/10000000000) (80450417/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1949529009/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (991606651/5000000000) := imul_nn (1949529009/10000000000) (991606651/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2703756063/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (298407427/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (187889419/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1025519447/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-345789631/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-675729019/5000000000) := imul_px (-345789631/2500000000) (-675729019/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (113093691/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (286820783/1250000000) := imul_nn (113093691/500000000) (286820783/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1320597539/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (204077029/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (376678937/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3320085711/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt102.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-500518139/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1237244231/5000000000) := imul_px (-500518139/2000000000) (-1237244231/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-481137609/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-91149837/2000000000) := imul_px (-481137609/10000000000) (-91149837/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-295498289/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-84187223/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2532293887/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1432168263/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt105.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt105.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt105.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt105.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-20290361/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-622692617/10000000000) := imul_px (-20290361/312500000) (-622692617/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-588042277/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-145201379/625000000) := imul_px (-588042277/2500000000) (-145201379/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-457821177/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1464564847/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (180124779/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (270557231/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt108.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt108.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt108.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt108.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1603870643/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (817771857/5000000000) := imul_nn (1603870643/10000000000) (817771857/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-842249377/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-528883/3200000) := imul_px (-842249377/5000000000) (-528883/3200000) hp14 hs14 (by norm_num)
  have hS14 : (-45482813/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (170978867/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-60174959/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1111644913/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (219482489/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (88860851/400000000) := imul_nn (219482489/1000000000) (88860851/400000000) hp15 hc15 (by norm_num)
  have hi15 : (354806369/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (94660089/2500000000) := imul_nn (354806369/10000000000) (94660089/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (78696433/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1196250071/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-574783803/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-733004557/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt114.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt114.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt114.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt114.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (514312229/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (42293013/400000000) := imul_nn (514312229/5000000000) (42293013/400000000) hp16 hc16 (by norm_num)
  have hi16 : (938232239/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (476640753/2500000000) := imul_nn (938232239/5000000000) (476640753/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2996035283/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3449825467/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (90862109/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (234711691/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt117.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt117.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt117.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt117.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-358590059/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-138172359/2000000000) := imul_px (-358590059/5000000000) (-138172359/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1952387697/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1980805829/10000000000) := imul_nn (1952387697/10000000000) (1980805829/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (455771033/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (344870459/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2679284569/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (788591071/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt120.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt120.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt120.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt120.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-928037201/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-45674211/250000000) := imul_px (-928037201/5000000000) (-45674211/250000000) hp18 hc18 (by norm_num)
  have hi18 : (3225391/39062500) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (853373449/10000000000) := imul_nn (3225391/39062500) (853373449/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (422780763/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (29124851/312500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (700996933/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4007737733/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt123.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt123.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt123.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt123.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-58539867/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1845628861/10000000000) := imul_px (-58539867/312500000) (-1845628861/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-322941381/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-310139301/5000000000) := imul_px (-322941381/5000000000) (-310139301/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1450494981/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-913633629/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2859101903/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3387459131/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt126.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt126.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt126.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt126.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-38868697/400000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-943588237/10000000000) := imul_px (-38868697/400000000) (-943588237/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-833216569/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1637276713/10000000000) := imul_px (-833216569/5000000000) (-1637276713/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1211106203/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-928610933/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (238533753/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (875091209/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt129.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt129.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt129.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt129.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (69752631/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (588619/19531250) := imul_nn (69752631/2500000000) (588619/19531250) hp21 hc21 (by norm_num)
  have hi21 : (-57755393/312500000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-911662751/5000000000) := imul_px (-57755393/312500000) (-911662751/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1071600941/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-777924469/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-655503811/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-18285771/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt132.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt132.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt132.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt132.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (647001517/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (330699693/2500000000) := imul_nn (647001517/5000000000) (330699693/2500000000) hp22 hc22 (by norm_num)
  have hi22 : (-25341127/200000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1238356881/10000000000) := imul_px (-25341127/200000000) (-1238356881/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-3317183/39062500) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-116525083/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1922560161/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-262299993/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2983363/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt135.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt135.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt135.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt135.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1737528413/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1761645533/10000000000) := imul_nn (1737528413/10000000000) (1761645533/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-261145789/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-29934073/1250000000) := imul_px (-261145789/10000000000) (-29934073/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (177665913/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1528595367/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-43674119/200000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1550972549/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2914243/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt138.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt138.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt138.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt138.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1538708689/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1566246247/10000000000) := imul_nn (1538708689/10000000000) (1566246247/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (741863281/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (768191377/10000000000) := imul_nn (741863281/10000000000) (768191377/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1213519127/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1547420807/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1441842669/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-195695293/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2849451/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt141.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt141.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt141.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt141.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (864983889/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (891871163/10000000000) := imul_nn (864983889/10000000000) (891871163/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (3568333/25000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1455125407/10000000000) := imul_nn (3568333/25000000) (1455125407/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3292022143/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3986712777/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-14509469/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (134468847/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2788557/16777216) := rpow_mid 26 (by norm_num) rp178 rp179 h1 h2
  have hx26r : (186568382056670010231/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373224732720077810693/8192000000000000000) := imul_nn (186568382056670010231/4096000000000000000) (373224732720077810693/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1642261/1048576) (1653995/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3219/2048) (5867/1048576) (by norm_num) hx26
  have hc26r : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (46142033/10000000000) := cos_encl2 _ (3219/2048) (isub (-32881107/5000000000) (46142033/10000000000) (imul_py (-1226271/1250000000) (-9810013/10000000000) pt144.1 hd26.1 (by norm_num)) (imul_px (-27976023/5000000000) (27976023/5000000000) pt144.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000050079/10000000000) := sin_encl2 _ (3219/2048) (iadd (4999891883/5000000000) (10000050079/10000000000) (imul_nn (156247479/156250000) (9999995189/10000000000) pt144.2 hd26.1 (by norm_num)) (imul_nx (-5489/1000000000) (5489/1000000000) pt144.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-32881107/5000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (46142033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (4999891883/5000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (10000050079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-10930401/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (119833/156250000) := imul_px (-10930401/10000000000) (119833/156250000) hp26 hc26 (by norm_num)
  have hi26 : (32821029/200000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (831058909/5000000000) := imul_nn (32821029/200000000) (831058909/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (1640545871/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3994382089/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1626541981/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2334462053/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-179435133/1000000000) (-730555583/5000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (2273942223/1000000000) (32643997993/10000000000) hT hI26 (by norm_num)
  have e3 := icmul (-142095213/5000000000) (1557829/78125000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (10330440237/5000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (31382288939/10000000000) := iadd (10330440237/5000000000) (31382288939/10000000000) (iadd (209450709/100000000) (31182886827/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (45870399517/10000000000) (27927761929/5000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-524342063/5000000000) (-28972779/400000000) hM hI26 (by norm_num)
  have f3 := icmul (426673377/100000000) (10803765817/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (844913931/2500000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (3559217571/2500000000) := isub (844913931/2500000000) (3559217571/2500000000) (isub (2912169937/625000000) (3556512999/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-3445199/10000000000) (2455071/5000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (11471133933/5000000000) (4648451719/2000000000) hT hi26 (by norm_num)
  have hY := iadd (22938822667/10000000000) (23247168737/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-152845487/10000000000) (53621991/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-746654489/10000000000) (-730780723/10000000000) hM hi26 (by norm_num)
  have hYI := isub (144483809/2500000000) (853898471/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1957880218179/10000000000) (-978459749519/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7099332809/5000000000) (3823618889/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (-750779713/5000000000) (214004159/1000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (14562963/62500000) (1271061017/5000000000) hwi hi26 (by norm_num)
  have hZ := iadd (414257327/5000000000) (585270453/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4179369/2500000000) (11729811/10000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-65084551923/2000000000) (-160570279071/5000000000) hw hi26 (by norm_num)
  have hZI := isub (160561920333/5000000000) (162717244713/5000000000) g3 g4 (by norm_num)
  have hPR2 : (22599879/25000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (19927884541/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3981949567/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (14990961927/10000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22599879/25000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3981949567/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (141/256) (71/128) (114553/8192) (2788557/16777216) (22599879/25000000) (3981949567/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (114553/8192) ≤ t) (h4 : t ≤ (28645/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114553/8192) ≤ t ∧ t ≤ (28645/2048) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39701044487288365371/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1985520098716508993/204800000000000000) := imul_nn (39701044487288365371/4096000000000000000) (1985520098716508993/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3575069/1048576) (3577571/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6985/2048) (1251/1048576) (by norm_num) hx2
  have hc2r : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818527691/5000000000) := cos_encl2 _ (6985/2048) (isub (-96434049/100000000) (-4818527691/5000000000) (imul_py (-2410058393/2500000000) (-964022671/1000000000) pt147.1 hd2.1 (by norm_num)) (imul_nx (-3097/9765625) (3097/9765625) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323336151/5000000000) := sin_encl2 _ (6985/2048) (iadd (-2669676691/10000000000) (-1323336151/5000000000) (imul_py (-2658175443/10000000000) (-53163471/200000000) pt147.2 hd2.1 (by norm_num)) (imul_nx (-179707/156250000) (179707/156250000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-96434049/100000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4818527691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2669676691/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1323336151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-164576881/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1312189887/2000000000) := imul_px (-164576881/250000000) (-1312189887/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-911228073/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-900933037/5000000000) := imul_px (-911228073/5000000000) (-900933037/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (85423119/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (687810113/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-911228073/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-900933037/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62924666751845620717/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6293949801784695271/409600000000000000) := imul_nn (62924666751845620717/4096000000000000000) (6293949801784695271/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (366475/131072) (366965/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2865/1024) (245/131072) (by norm_num) hx3
  have hc3r : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9408688779/10000000000) := cos_encl2 _ (2865/1024) (isub (-2355326021/2500000000) (-9408688779/10000000000) (imul_py (-588437791/625000000) (-9414988207/10000000000) pt148.1 hd3.1 (by norm_num)) (imul_px (-1574857/2500000000) (1574857/2500000000) pt148.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (846928839/2500000000) := sin_encl2 _ (2865/1024) (iadd (3352512381/10000000000) (846928839/2500000000) (imul_nn (842527731/2500000000) (3370116813/10000000000) pt148.2 hd3.1 (by norm_num)) (imul_nx (-17598543/10000000000) (17598543/10000000000) pt148.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2355326021/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9408688779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3352512381/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (846928839/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5144245457/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2557677643/5000000000) := imul_px (-5144245457/10000000000) (-2557677643/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (45567699/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1849769329/10000000000) := imul_nn (45567699/250000000) (1849769329/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1727320697/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1676304721/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (125907/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9580651/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79402088974629997887/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (397104019743047431/20480000000000000) := imul_nn (79402088974629997887/4096000000000000000) (397104019743047431/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (140435/262144) (141677/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (551/1024) (621/262144) (by norm_num) hx4
  have hc4r : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343962103/400000000) := cos_encl2 _ (551/1024) (isub (8574747291/10000000000) (343962103/400000000) (imul_nn (1717377577/2000000000) (8586911981/10000000000) pt149.1 hd4.1 (by norm_num)) (imul_px (-6070297/5000000000) (6070297/5000000000) pt149.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5145275197/10000000000) := sin_encl2 _ (551/1024) (iadd (5104577279/10000000000) (5145275197/10000000000) (imul_nn (5124919047/10000000000) (5124933429/10000000000) pt149.2 hd4.1 (by norm_num)) (imul_px (-2542721/1250000000) (2542721/1250000000) pt149.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8574747291/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (343962103/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5104577279/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5145275197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3974349567/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4007258623/10000000000) := imul_nn (3974349567/10000000000) (4007258623/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1182972151/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2397758151/10000000000) := imul_nn (1182972151/5000000000) (2397758151/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (224702887/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1165476951/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (591549029/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1222830703/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184365941182956579351/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (922046980034005771/40960000000000000) := imul_nn (184365941182956579351/8192000000000000000) (922046980034005771/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3833617/1048576) (3839215/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7493/2048) (2799/1048576) (by norm_num) hx5
  have hc5r : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2169835969/2500000000) := cos_encl2 _ (7493/2048) (isub (-4352883553/5000000000) (-2169835969/2500000000) (imul_py (-271642843/312500000) (-4346270003/5000000000) pt150.1 hd5.1 (by norm_num)) (imul_nx (-1319613/1000000000) (1319613/1000000000) pt150.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920381929/10000000000) := sin_encl2 _ (7493/2048) (iadd (-4966806301/10000000000) (-4920381929/10000000000) (imul_py (-2471801461/5000000000) (-1235896327/2500000000) pt150.2 hd5.1 (by norm_num)) (imul_nx (-23203379/10000000000) (23203379/10000000000) pt150.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4352883553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2169835969/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4966806301/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4920381929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-179389759/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3554486219/10000000000) := imul_px (-179389759/500000000) (-3554486219/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2046905631/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1007531791/5000000000) := imul_px (-2046905631/10000000000) (-1007531791/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-134076631/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1223532317/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (63858097/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6728091/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205251422478374391913/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2052997999842525181/81920000000000000) := imul_nn (205251422478374391913/8192000000000000000) (2052997999842525181/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6506973/1048576) (6513187/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12715/2048) (3107/1048576) (by norm_num) hx6
  have hc6r : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987165803/5000000000) := cos_encl2 _ (12715/2048) (isub (62311661/62500000) (4987165803/5000000000) (imul_nn (4986038397/5000000000) (2493030143/2500000000) pt151.1 hd6.1 (by norm_num)) (imul_nx (-1105517/5000000000) (1105517/5000000000) pt151.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-358323289/5000000000) := sin_encl2 _ (12715/2048) (iadd (-775745961/10000000000) (-358323289/5000000000) (imul_py (-186549477/2500000000) (-746194631/10000000000) pt151.2 hd6.1 (by norm_num)) (imul_px (-29548053/10000000000) (29548053/10000000000) pt151.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (62311661/62500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4987165803/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-775745961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-358323289/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (147610873/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (371785823/1000000000) := imul_nn (147610873/400000000) (371785823/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-144576781/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-66315353/2500000000) := imul_px (-144576781/5000000000) (-66315353/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (469901103/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2494325913/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (30136923/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (41334103/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (222909845304626277587/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2787029810985748179/102400000000000000) := imul_nn (222909845304626277587/8192000000000000000) (2787029810985748179/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1089343/524288) (1092801/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2131/1024) (1729/524288) (by norm_num) hx7
  have hc7r : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1213805829/2500000000) := cos_encl2 _ (2131/1024) (isub (-2456402197/5000000000) (-1213805829/2500000000) (imul_py (-976805427/2000000000) (-195360023/400000000) pt152.1 hd7.1 (by norm_num)) (imul_px (-28777259/10000000000) (28777259/10000000000) pt152.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8742290101/10000000000) := sin_encl2 _ (2131/1024) (iadd (8710029503/10000000000) (8742290101/10000000000) (imul_nn (2181534019/2500000000) (1090772941/1250000000) pt152.2 hd7.1 (by norm_num)) (imul_nx (-16106573/10000000000) (16106573/10000000000) pt152.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2456402197/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1213805829/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8710029503/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8742290101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1682153081/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-329969427/2000000000) := imul_px (-1682153081/10000000000) (-329969427/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2959743823/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2993375889/10000000000) := imul_nn (2959743823/10000000000) (2993375889/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (333676217/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (422239389/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1494940373/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3158712301/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238206266923943146253/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11913120592288884983/409600000000000000) := imul_nn (238206266923943146253/8192000000000000000) (11913120592288884983/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4136809/1048576) (4144279/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8087/2048) (3735/1048576) (by norm_num) hx8
  have hc8r : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3444957053/5000000000) := cos_encl2 _ (8087/2048) (isub (-1388283003/2000000000) (-3444957053/5000000000) (imul_py (-6915686497/10000000000) (-27014229/39062500) pt153.1 hd8.1 (by norm_num)) (imul_nx (-12864259/5000000000) (12864259/5000000000) pt153.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7198428067/10000000000) := sin_encl2 _ (8087/2048) (iadd (-7247740877/10000000000) (-7198428067/10000000000) (imul_py (-902888423/1250000000) (-180576539/250000000) pt153.2 hd8.1 (by norm_num)) (imul_nx (-24633493/10000000000) (24633493/10000000000) pt153.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1388283003/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3444957053/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7247740877/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7198428067/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2208224479/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-67940839/312500000) := imul_px (-2208224479/10000000000) (-67940839/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-576418453/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-113572909/500000000) := imul_px (-576418453/2500000000) (-113572909/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-308174409/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-132962807/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (342103467/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (887254121/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62924666751872197013/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12587899603564308919/409600000000000000) := imul_nn (62924666751872197013/2048000000000000000) (12587899603564308919/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (366475/65536) (366965/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2865/512) (245/65536) (by norm_num) hx9
  have hc9r : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (484511637/625000000) := cos_encl2 _ (2865/512) (isub (7704684869/10000000000) (484511637/625000000) (imul_nn (7728408527/10000000000) (3864231267/5000000000) pt154.1 hd9.1 (by norm_num)) (imul_nx (-11861829/5000000000) (11861829/5000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6316996641/10000000000) := sin_encl2 _ (2865/512) (iadd (-6374825207/10000000000) (-6316996641/10000000000) (imul_py (-6345933097/10000000000) (-6345888751/10000000000) pt154.2 hd9.1 (by norm_num)) (imul_px (-2889211/1000000000) (2889211/1000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7704684869/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (484511637/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6374825207/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6316996641/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (28468087/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (577810679/2500000000) := imul_nn (28468087/125000000) (577810679/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-95029763/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-933628373/5000000000) := imul_px (-95029763/500000000) (-933628373/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (147314983/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (490807323/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-608194163/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-7840021/80000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26376803015763972983/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6595754998883999901/204800000000000000) := imul_nn (26376803015763972983/819200000000000000) (6595754998883999901/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (820317/1048576) (828323/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (805/1024) (4003/1048576) (by norm_num) hx10
  have hc10r : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7092885189/10000000000) := cos_encl2 _ (805/1024) (isub (7038805623/10000000000) (7092885189/10000000000) (imul_nn (7065819661/10000000000) (7065871151/10000000000) pt155.1 hd10.1 (by norm_num)) (imul_px (-13507019/5000000000) (13507019/5000000000) pt155.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (887904379/1250000000) := sin_encl2 _ (805/1024) (iadd (7049234717/10000000000) (887904379/1250000000) (imul_nn (1769052273/2500000000) (7076260657/10000000000) pt155.2 hd10.1 (by norm_num)) (imul_px (-43159/16000000) (43159/16000000) pt155.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7038805623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7092885189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (7049234717/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (887904379/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1962507187/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (498863711/2500000000) := imul_nn (1962507187/10000000000) (498863711/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1965414949/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (399673317/2000000000) := imul_nn (1965414949/10000000000) (399673317/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1349541051/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (297706949/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (749026623/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (25459099/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137343048592382228501/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13737542017866977727/409600000000000000) := imul_nn (137343048592382228501/4096000000000000000) (13737542017866977727/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1108915/524288) (1113165/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1085/512) (2125/524288) (by norm_num) hx11
  have hc11r : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2589059107/5000000000) := cos_encl2 _ (1085/512) (isub (-327958669/625000000) (-2589059107/5000000000) (imul_py (-1303187467/2500000000) (-104254141/200000000) pt156.1 hd11.1 (by norm_num)) (imul_px (-8647209/2500000000) (8647209/2500000000) pt156.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4277507777/5000000000) := sin_encl2 _ (1085/512) (iadd (266021553/312500000) (4277507777/5000000000) (imul_nn (1066727197/1250000000) (4266943837/5000000000) pt156.2 hd11.1 (by norm_num)) (imul_nx (-528197/250000000) (528197/250000000) pt156.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-327958669/625000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2589059107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (266021553/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4277507777/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1400747101/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-85586287/625000000) := imul_px (-1400747101/10000000000) (-85586287/625000000) hp11 hc11 (by norm_num)
  have hi11 : (2251225557/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2283712547/10000000000) := imul_nn (2251225557/10000000000) (2283712547/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1298335001/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (803844449/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (150012609/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3302076507/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284653511453057427839/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14236030196640567997/409600000000000000) := imul_nn (284653511453057427839/8192000000000000000) (14236030196640567997/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3493659/1048576) (3502309/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (427/128) (4325/1048576) (by norm_num) hx12
  have hc12r : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9803694933/10000000000) := cos_encl2 _ (427/128) (isub (-4909854861/5000000000) (-9803694933/10000000000) (imul_py (-9811744059/10000000000) (-2452915149/2500000000) pt157.1 hd12.1 (by norm_num)) (imul_nx (-7965663/10000000000) (7965663/10000000000) pt157.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1890751211/10000000000) := sin_encl2 _ (427/128) (iadd (-492926873/2500000000) (-1890751211/10000000000) (imul_py (-965618783/5000000000) (-1931221137/10000000000) pt157.2 hd12.1 (by norm_num)) (imul_nx (-20234963/5000000000) (20234963/5000000000) pt157.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4909854861/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9803694933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-492926873/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1890751211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2498654047/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2470478863/10000000000) := imul_px (-2498654047/10000000000) (-2470478863/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-62713347/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-238229613/5000000000) := imul_px (-62713347/1250000000) (-238229613/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-600159523/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-172557993/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (624636351/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2825617281/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (293822643745183997247/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1469459486890226147/40960000000000000) := imul_nn (293822643745183997247/8192000000000000000) (1469459486890226147/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1166827/262144) (1169173/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (9125/2048) (1173/262144) (by norm_num) hx13
  have hc13r : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496782033/10000000000) := cos_encl2 _ (9125/2048) (isub (-1291682537/5000000000) (-2496782033/10000000000) (imul_py (-2540086269/10000000000) (-1270030419/5000000000) pt158.1 hd13.1 (by norm_num)) (imul_nx (-8655761/2000000000) (8655761/2000000000) pt158.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9660556727/10000000000) := sin_encl2 _ (9125/2048) (iadd (-9683385501/10000000000) (-9660556727/10000000000) (imul_py (-9672019529/10000000000) (-9671922699/10000000000) pt158.2 hd13.1 (by norm_num)) (imul_nx (-2841493/2500000000) (2841493/2500000000) pt158.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1291682537/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2496782033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9683385501/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9660556727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-157248641/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-601852297/10000000000) := imul_px (-157248641/2500000000) (-601852297/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-58942471/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2328688763/10000000000) := imul_px (-58942471/250000000) (-2328688763/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-182931361/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-732321131/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (35211641/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (248464259/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3778899178491364987/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1889894930171366851/51200000000000000) := imul_nn (3778899178491364987/102400000000000000) (1889894930171366851/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5753859/1048576) (5763069/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11247/2048) (4605/1048576) (by norm_num) hx14
  have hc14r : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3529565593/5000000000) := cos_encl2 _ (11247/2048) (isub (3498289431/5000000000) (3529565593/5000000000) (imul_nn (7027821137/10000000000) (7027888911/10000000000) pt159.1 hd14.1 (by norm_num)) (imul_nx (-1249691/400000000) (1249691/400000000) pt159.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3541525933/5000000000) := sin_encl2 _ (11247/2048) (iadd (-1786212203/2500000000) (-3541525933/5000000000) (imul_py (-7113984641/10000000000) (-7113916037/10000000000) pt159.2 hd14.1 (by norm_num)) (imul_px (-30864171/10000000000) (30864171/10000000000) pt159.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3498289431/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3529565593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1786212203/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3541525933/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (404652857/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1650006597/10000000000) := imul_nn (404652857/2500000000) (1650006597/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1670042299/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-13108931/80000000) := imul_px (-1670042299/10000000000) (-13108931/80000000) hp14 hs14 (by norm_num)
  have hS14 : (-105351091/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (37072867/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-305839147/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1141687857/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310215274686753896863/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60603201570780011/1600000000000000) := imul_nn (310215274686753896863/8192000000000000000) (60603201570780011/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (176981/1048576) (186539/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (355/2048) (4779/1048576) (by norm_num) hx15
  have hc15r : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1232250367/1250000000) := cos_encl2 _ (355/2048) (isub (984217933/1000000000) (1232250367/1250000000) (imul_nn (9850039981/10000000000) (1970028457/2000000000) pt160.1 hd15.1 (by norm_num)) (imul_px (-7860651/10000000000) (7860651/10000000000) pt160.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (221203011/1250000000) := sin_encl2 _ (355/2048) (iadd (26247187/156250000) (221203011/1250000000) (imul_nn (1724713071/10000000000) (344946197/2000000000) pt160.2 hd15.1 (by norm_num)) (imul_px (-44893103/10000000000) (44893103/10000000000) pt160.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (984217933/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1232250367/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (26247187/156250000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (221203011/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2191431541/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (554574861/2500000000) := imul_nn (2191431541/10000000000) (554574861/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (93505979/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (2488813/62500000) := imul_nn (93505979/2500000000) (2488813/62500000) hp15 hs15 (by norm_num)
  have hS15 : (1980729359/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2403663779/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1155171819/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-743477777/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158804177949313033813/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3971040197429208201/102400000000000000) := imul_nn (158804177949313033813/4096000000000000000) (3971040197429208201/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1123481/1048576) (1133415/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (551/512) (4967/1048576) (by norm_num) hx16
  have hc16r : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4788703161/10000000000) := cos_encl2 _ (551/512) (isub (1176316631/2500000000) (4788703161/10000000000) (imul_nn (4746958213/10000000000) (296688217/625000000) pt161.1 hd16.1 (by norm_num)) (imul_px (-41691689/10000000000) (41691689/10000000000) pt161.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2205989143/2500000000) := sin_encl2 _ (551/512) (iadd (548680349/625000000) (2205989143/2500000000) (imul_nn (1760274341/2000000000) (8801470451/10000000000) pt161.2 hd16.1 (by norm_num)) (imul_px (-22486121/10000000000) (22486121/10000000000) pt161.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1176316631/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4788703161/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (548680349/625000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2205989143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (505409709/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (64996739/625000000) := imul_nn (505409709/5000000000) (64996739/625000000) hp16 hc16 (by norm_num)
  have hi16 : (471485939/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1916271301/10000000000) := imul_nn (471485939/2500000000) (1916271301/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2991548777/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3443611603/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (730771937/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (293198381/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81138272050391007907/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16231479248103188919/409600000000000000) := imul_nn (81138272050391007907/2048000000000000000) (16231479248103188919/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (503087/262144) (505553/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (985/512) (1233/262144) (by norm_num) hx17
  have hc17r : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3413269411/10000000000) := cos_encl2 _ (985/512) (isub (-3501576657/10000000000) (-3413269411/10000000000) (imul_py (-3457442157/10000000000) (-3457403911/10000000000) pt162.1 hd17.1 (by norm_num)) (imul_px (-88269/20000000) (88269/20000000) pt162.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4699775079/5000000000) := sin_encl2 _ (985/512) (iadd (9366922053/10000000000) (4699775079/5000000000) (imul_nn (586449013/625000000) (9383288003/10000000000) pt162.2 hd17.1 (by norm_num)) (imul_nx (-3252431/2000000000) (3252431/2000000000) pt162.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3501576657/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3413269411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9366922053/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4699775079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-735454371/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-141803049/2000000000) := imul_px (-735454371/10000000000) (-141803049/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (972863513/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (493559111/2500000000) := imul_nn (972863513/5000000000) (493559111/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1128047203/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1367298179/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2676498963/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (196689373/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41387594497771449359/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (827946990049612837/20480000000000000) := imul_nn (41387594497771449359/1024000000000000000) (827946990049612837/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2850337/1048576) (2860511/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5577/2048) (5087/1048576) (by norm_num) hx18
  have hc18r : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9117385739/10000000000) := cos_encl2 _ (5577/2048) (isub (-9156919433/10000000000) (-9117385739/10000000000) (imul_py (-9137206349/10000000000) (-9137098823/10000000000) pt163.1 hd18.1 (by norm_num)) (imul_px (-4928271/2500000000) (4928271/2500000000) pt163.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (410775731/1000000000) := sin_encl2 _ (5577/2048) (iadd (4019054077/10000000000) (410775731/1000000000) (imul_nn (507922723/1250000000) (4063429603/10000000000) pt163.2 hd18.1 (by norm_num)) (imul_nx (-44327707/10000000000) (44327707/10000000000) pt163.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9156919433/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9117385739/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4019054077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (410775731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1863670823/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-229348589/1250000000) := imul_px (-1863670823/10000000000) (-229348589/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (80879709/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (209008813/2500000000) := imul_nn (80879709/1000000000) (209008813/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (392423583/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (449903823/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3485296053/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (199153261/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337294318380345406947/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2108586363956208493/51200000000000000) := imul_nn (337294318380345406947/8192000000000000000) (2108586363956208493/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (910821/262144) (913435/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3563/1024) (1307/262144) (by norm_num) hx19
  have hc19r : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354471277/2500000000) := cos_encl2 _ (3563/1024) (isub (-9451058901/10000000000) (-2354471277/2500000000) (imul_py (-9434530637/10000000000) (-2358603343/2500000000) pt164.1 hd19.1 (by norm_num)) (imul_nx (-2066033/1250000000) (2066033/1250000000) pt164.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1633990681/5000000000) := sin_encl2 _ (3563/1024) (iadd (-3362100109/10000000000) (-1633990681/5000000000) (imul_py (-1657530669/5000000000) (-3315020133/10000000000) pt164.2 hd19.1 (by norm_num)) (imul_nx (-47038771/10000000000) (47038771/10000000000) pt164.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9451058901/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354471277/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3362100109/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1633990681/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-466774731/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-114954103/625000000) := imul_px (-466774731/2500000000) (-114954103/625000000) hp19 hc19 (by norm_num)
  have hi19 : (-664197903/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-319110171/5000000000) := imul_px (-664197903/10000000000) (-319110171/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1474675341/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-469729001/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (56421963/200000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1672422439/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343170119132322422097/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (17162550195195947623/409600000000000000) := imul_nn (343170119132322422097/8192000000000000000) (17162550195195947623/409600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2197693/524288) (2202947/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8595/2048) (2627/524288) (by norm_num) hx20
  have hc20r : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2443508437/5000000000) := cos_encl2 _ (8595/2048) (isub (-198970497/400000000) (-2443508437/5000000000) (imul_py (-2465335299/5000000000) (-4930608701/10000000000) pt165.1 hd20.1 (by norm_num)) (imul_nx (-43591827/10000000000) (43591827/10000000000) pt165.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8675098217/10000000000) := sin_encl2 _ (8595/2048) (iadd (-1744923743/2000000000) (-8675098217/10000000000) (imul_py (-543744567/625000000) (-434990193/500000000) pt165.2 hd20.1 (by norm_num)) (imul_nx (-24705643/10000000000) (24705643/10000000000) pt165.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-198970497/400000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2443508437/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1744923743/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8675098217/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-47765691/500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-231909443/2500000000) := imul_px (-47765691/500000000) (-231909443/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-418893703/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-411669787/2500000000) := imul_px (-418893703/2500000000) (-411669787/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-2429989161/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-933547887/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (572761669/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (169816573/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (348759178808423365993/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (109012931535766433/2560000000000000) := imul_nn (348759178808423365993/8192000000000000000) (109012931535766433/2560000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2555243/524288) (2560661/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (1249/256) (2709/524288) (by norm_num) hx21
  have hc21r : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (341688683/2000000000) := cos_encl2 _ (1249/256) (isub (803255269/5000000000) (341688683/2000000000) (imul_nn (1657465913/10000000000) (41437201/250000000) pt166.1 hd21.1 (by norm_num)) (imul_nx (-407643/80000000) (407643/80000000) pt166.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9852984151/10000000000) := sin_encl2 _ (1249/256) (iadd (-616890269/625000000) (-9852984151/10000000000) (imul_py (-197233601/200000000) (-1972309681/2000000000) pt166.2 hd21.1 (by norm_num)) (imul_px (-4282127/5000000000) (4282127/5000000000) pt166.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (803255269/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (341688683/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-616890269/625000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9852984151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (74200139/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (2555273/80000000) := imul_nn (74200139/2500000000) (2555273/80000000) hp21 hc21 (by norm_num)
  have hi21 : (-1845332461/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1820324929/10000000000) := imul_px (-1845332461/10000000000) (-1820324929/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-426637721/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1547686649/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-699809123/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-122159199/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354088186159447149269/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (17708582215294931277/409600000000000000) := imul_nn (354088186159447149269/8192000000000000000) (17708582215294931277/409600000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5792899/1048576) (5803901/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11325/2048) (5501/1048576) (by norm_num) hx22
  have hc22r : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7329559879/10000000000) := cos_encl2 _ (11325/2048) (isub (1451535827/2000000000) (7329559879/10000000000) (imul_nn (3646784661/5000000000) (1823417423/2500000000) pt167.1 hd22.1 (by norm_num)) (imul_nx (-35890187/10000000000) (35890187/10000000000) pt167.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1700717189/2500000000) := sin_encl2 _ (11325/2048) (iadd (-1719872613/2500000000) (-1700717189/2500000000) (imul_py (-1710306669/2500000000) (-1710283133/2500000000) pt167.2 hd22.1 (by norm_num)) (imul_px (-1195743/312500000) (1195743/312500000) pt167.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1451535827/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7329559879/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1719872613/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1700717189/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (326672359/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (667831741/5000000000) := imul_nn (326672359/2500000000) (667831741/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-626823733/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1224804317/10000000000) := imul_px (-626823733/5000000000) (-1224804317/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-826499169/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-212023167/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1953456589/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-336740879/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2983363/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179590134458611890959/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (17963246363063239263/409600000000000000) := imul_nn (179590134458611890959/4096000000000000000) (17963246363063239263/409600000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3222343/524288) (3227833/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (6299/1024) (2745/524288) (by norm_num) hx23
  have hc23r : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4960063621/5000000000) := cos_encl2 _ (6299/1024) (isub (4953114089/5000000000) (4960063621/5000000000) (imul_nn (9913109773/10000000000) (9913245647/10000000000) pt168.1 hd23.1 (by norm_num)) (imul_nx (-1376319/2000000000) (1376319/2000000000) pt168.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1262446537/10000000000) := sin_encl2 _ (6299/1024) (iadd (-1366269559/10000000000) (-1262446537/10000000000) (imul_py (-82147941/625000000) (-16429363/125000000) pt168.2 hd23.1 (by norm_num)) (imul_px (-51902503/10000000000) (51902503/10000000000) pt168.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4953114089/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4960063621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1366269559/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1262446537/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1740101611/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (882009881/5000000000) := imul_nn (1740101611/10000000000) (882009881/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-48590637/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-22175799/1000000000) := imul_px (-48590637/2000000000) (-22175799/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (456801221/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (310399319/2000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1098204887/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-784360753/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2914243/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364055600427740005553/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (18207070394068521547/409600000000000000) := imul_nn (364055600427740005553/8192000000000000000) (18207070394068521547/409600000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (240165/524288) (245723/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (949/2048) (2779/524288) (by norm_num) hx24
  have hc24r : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4484582589/5000000000) := cos_encl2 _ (949/2048) (isub (8921655683/10000000000) (4484582589/5000000000) (imul_nn (4472673799/5000000000) (8945473263/10000000000) pt169.1 hd24.1 (by norm_num)) (imul_px (-4738383/2000000000) (4738383/2000000000) pt169.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4517148121/10000000000) := sin_encl2 _ (949/2048) (iadd (552781747/1250000000) (4517148121/10000000000) (imul_nn (4469669653/10000000000) (1117433111/2500000000) pt169.2 hd24.1 (by norm_num)) (imul_px (-47415677/10000000000) (47415677/10000000000) pt169.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8921655683/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4484582589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (552781747/1250000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4517148121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (765295589/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1557965687/10000000000) := imul_nn (765295589/5000000000) (1557965687/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (758677891/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (156927911/2000000000) := imul_nn (758677891/10000000000) (156927911/2000000000) hp24 hs24 (by norm_num)
  have hS24 : (122209681/500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1554981141/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1437731883/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-784081951/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2849451/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46091485295752347071/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (18440939600675068171/409600000000000000) := imul_nn (46091485295752347071/1024000000000000000) (18440939600675068171/409600000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (539399/524288) (545017/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (1059/1024) (2809/524288) (by norm_num) hx25
  have hc25r : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1289589481/2500000000) := cos_encl2 _ (1059/1024) (isub (5066191033/10000000000) (1289589481/2500000000) (imul_nn (511223779/1000000000) (5112311167/10000000000) pt170.1 hd25.1 (by norm_num)) (imul_px (-46046757/10000000000) (46046757/10000000000) pt170.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8621823211/10000000000) := sin_encl2 _ (1059/1024) (iadd (2141729741/2500000000) (8621823211/10000000000) (imul_nn (859430941/1000000000) (1718886553/2000000000) pt170.2 hd25.1 (by norm_num)) (imul_px (-13695223/5000000000) (13695223/5000000000) pt170.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (5066191033/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1289589481/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2141729741/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8621823211/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (169938339/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (175219633/2000000000) := imul_nn (169938339/2000000000) (175219633/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (1436826967/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (366083723/2500000000) := imul_nn (1436826967/10000000000) (366083723/2500000000) hp25 hs25 (by norm_num)
  have hS25 : (658777063/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3986060447/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-226229/2500000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (680252941/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2788557/16777216) := rpow_mid 26 (by norm_num) rp178 rp179 h1 h2
  have hx26r : (373224732719866574961/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (18665635066330220749/409600000000000000) := imul_nn (373224732719866574961/8192000000000000000) (18665635066330220749/409600000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1653529/1048576) (1665255/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3241/2048) (5863/1048576) (by norm_num) hx26
  have hc26r : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61317443/10000000000) := cos_encl2 _ (3241/2048) (isub (-173139443/10000000000) (-61317443/10000000000) (imul_py (-1465367/125000000) (-58613763/5000000000) pt171.1 hd26.1 (by norm_num)) (imul_px (-55910083/10000000000) (55910083/10000000000) pt171.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999968317/10000000000) := sin_encl2 _ (3241/2048) (iadd (156226579/156250000) (9999968317/10000000000) (imul_nn (2499789133/2500000000) (9999312841/10000000000) pt171.2 hd26.1 (by norm_num)) (imul_nx (-163869/2500000000) (163869/2500000000) pt171.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-173139443/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-61317443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (156226579/156250000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9999968317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-3597209/1250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-402509/400000000) := imul_px (-3597209/1250000000) (-402509/400000000) hp26 hc26 (by norm_num)
  have hi26 : (820420473/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1662104229/10000000000) := imul_nn (820420473/5000000000) (1662104229/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3265107643/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1987998861/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (163993603/1000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (234235717/1000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-1786092727/10000000000) (-1453993247/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (22932079107/10000000000) (6552423939/2000000000) hT hI26 (by norm_num)
  have e3 := icmul (-46763717/625000000) (-5232617/200000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (5099441727/2500000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (15523247799/5000000000) := iadd (5099441727/2500000000) (15523247799/5000000000) (iadd (1057299319/500000000) (1956757903/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (22828849843/5000000000) (5561155017/1000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-26305769/250000000) (-730284013/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (10665466149/2500000000) (21607354977/5000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (634654749/2000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (7000958167/5000000000) := isub (634654749/2000000000) (7000958167/5000000000) (isub (46387983699/10000000000) (5666378093/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4481057/10000000000) (1292747/1000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (11472366509/5000000000) (232475467/100000000) hT hi26 (by norm_num)
  have hY := iadd (917968563/400000000) (2326047417/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-80501603/2000000000) (-140712321/10000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-149329677/2000000000) (-730686983/10000000000) hM hi26 (by norm_num)
  have hYI := isub (41022371/1250000000) (9467751/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-489700523019/2500000000) (-1957841155677/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2840402603/2000000000) (3059616089/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (985060857/5000000000) (1409244103/2500000000) hw hr26 (by norm_num)
  have g2 := imul_nn (2330324447/10000000000) (2542700421/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (4300446161/10000000000) (8179676833/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8804863/2000000000) (-2858219/2000000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-162786662051/5000000000) (-321250593399/10000000000) hw hi26 (by norm_num)
  have hZI := isub (80301642271/2500000000) (325559033007/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1097664163/1250000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (9799052737/5000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3899813947/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (1488128529/1000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1097664163/1250000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3899813947/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (141/256) (71/128) (28645/2048) (2788557/16777216) (1097664163/1250000000) (3899813947/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp181 rp182 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt180.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt180.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt180.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt180.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6577471033/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-655541457/1000000000) := imul_px (-6577471033/10000000000) (-655541457/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-886377547/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-87603747/500000000) := imul_px (-886377547/5000000000) (-87603747/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3422528967/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (344458543/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-886377547/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-87603747/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp184 rp185 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt183.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt183.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt183.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt183.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-15944863/31250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1268360301/2500000000) := imul_px (-15944863/31250000) (-1268360301/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (934773057/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1896730079/10000000000) := imul_nn (934773057/5000000000) (1896730079/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1679827193/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-814427887/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4839551/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (144655139/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp187 rp188 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt186.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt186.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt186.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt186.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3984862021/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4017672897/10000000000) := imul_nn (3984862021/10000000000) (4017672897/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (574652779/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (291299061/1250000000) := imul_nn (574652779/2500000000) (291299061/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (576258707/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2388817123/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (299425267/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2475047627/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp190 rp191 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt189.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt189.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt189.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt189.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-224856821/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1781963117/5000000000) := imul_px (-224856821/625000000) (-1781963117/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1977260549/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1944372757/10000000000) := imul_px (-1977260549/10000000000) (-1944372757/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-323168577/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1175109111/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (418141587/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (53067487/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp193 rp194 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt192.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt192.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt192.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt192.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (228681999/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3686737451/10000000000) := imul_nn (228681999/625000000) (3686737451/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-88104499/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-65470827/2000000000) := imul_px (-88104499/2500000000) (-65470827/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (591559419/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (125581417/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (65723591/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (40664147/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp196 rp197 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt195.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt195.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt195.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt195.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-806413751/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1580843993/10000000000) := imul_px (-806413751/5000000000) (-1580843993/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (593661353/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3001626269/10000000000) := imul_nn (593661353/2000000000) (3001626269/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (376705087/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (930784347/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (758507589/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (801236751/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp199 rp200 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt198.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt198.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt198.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt198.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2236596297/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-220246729/1000000000) := imul_px (-2236596297/10000000000) (-220246729/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2242073563/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2207939621/10000000000) := imul_px (-2242073563/10000000000) (-2207939621/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1483186123/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1271682943/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (791956793/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (997007383/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp202 rp203 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt201.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt201.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt201.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt201.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (110864929/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (56271919/250000000) := imul_nn (110864929/500000000) (56271919/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-966438927/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1899644039/10000000000) := imul_px (-966438927/5000000000) (-1899644039/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (734112457/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (979193817/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1140921061/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-56414791/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp205 rp206 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt204.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt204.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt204.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt204.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1989179739/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2022450821/10000000000) := imul_nn (1989179739/10000000000) (2022450821/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1902035613/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (967606503/5000000000) := imul_nn (1902035613/10000000000) (967606503/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (680823049/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1500822319/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (95139319/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (20651527/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp208 rp209 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt207.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt207.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt207.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt207.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-266697519/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-162818951/1250000000) := imul_px (-266697519/2000000000) (-162818951/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2262456367/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2294566133/10000000000) := imul_nn (2262456367/10000000000) (2294566133/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1389804601/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (169909303/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3023570919/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3327142483/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp211 rp212 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt210.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt210.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt210.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt210.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1242738961/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1228914963/5000000000) := imul_px (-1242738961/5000000000) (-1228914963/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-27299483/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1646033/40000000) := imul_px (-27299483/625000000) (-1646033/40000000) hp12 hs12 (by norm_num)
  have hS12 : (-1095673321/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-740954/9765625) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2586779191/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2915634233/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt213.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt213.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt213.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt213.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-681578233/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-5235157/80000000) := imul_px (-681578233/10000000000) (-5235157/80000000) hp13 hc13 (by norm_num)
  have hi13 : (-7244197/31250000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2289097421/10000000000) := imul_px (-7244197/31250000) (-2289097421/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-888625777/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1413131521/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (268636151/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (156634203/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp217 rp218 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt216.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt216.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt216.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt216.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (779453167/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1590374589/10000000000) := imul_nn (779453167/5000000000) (1590374589/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-84723421/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-103929353/625000000) := imul_px (-84723421/500000000) (-103929353/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-10917261/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (44310767/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1425832269/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-259083209/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp220 rp221 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt219.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt219.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt219.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt219.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (435606529/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (137764717/625000000) := imul_nn (435606529/2000000000) (137764717/625000000) hp15 hc15 (by norm_num)
  have hi15 : (311463461/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (67041343/2000000000) := imul_nn (311463461/10000000000) (67041343/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (78387497/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (119073927/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-139296101/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-701126121/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp223 rp224 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt222.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt222.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt222.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt222.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (42027803/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (540027583/5000000000) := imul_nn (42027803/400000000) (540027583/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1837032889/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1867359333/10000000000) := imul_nn (1837032889/10000000000) (1867359333/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1204153/4000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1730766853/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (722664081/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (291558303/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp226 rp227 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt225.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt225.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt225.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt225.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-336589311/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-323479041/5000000000) := imul_px (-336589311/5000000000) (-323479041/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1943501053/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (985782923/5000000000) := imul_nn (1943501053/10000000000) (985782923/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1168601939/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (351821953/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1333082567/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1568899529/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp229 rp230 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt228.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt228.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt228.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt228.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1819188587/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1790234643/10000000000) := imul_px (-1819188587/10000000000) (-1790234643/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (42540913/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (439223073/5000000000) := imul_nn (42540913/500000000) (439223073/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (518015291/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1024340981/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1758491697/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1004061301/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp232 rp233 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt231.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt231.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt231.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt231.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1863608679/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-45912677/250000000) := imul_px (-1863608679/10000000000) (-45912677/250000000) hp19 hc19 (by norm_num)
  have hi19 : (-602311407/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-288666557/5000000000) := imul_px (-602311407/10000000000) (-288666557/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-336398347/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-812166099/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2914671987/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (343891209/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp235 rp236 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt234.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt234.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt234.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt234.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-992870691/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-965134947/10000000000) := imul_px (-992870691/10000000000) (-965134947/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-162775093/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-99936169/625000000) := imul_px (-162775093/1000000000) (-99936169/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-2338464079/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-888650523/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1286921057/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (919966693/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp238 rp239 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt237.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt237.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt237.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt237.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (119720883/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (130669583/5000000000) := imul_nn (119720883/5000000000) (130669583/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1831554853/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1807287057/10000000000) := imul_px (-1831554853/10000000000) (-1807287057/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2099022313/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-37899047/250000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-136158449/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (32646329/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp241 rp242 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt240.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt240.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt240.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt240.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1252876233/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1281218309/10000000000) := imul_nn (1252876233/10000000000) (1281218309/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-255617339/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-6248751/50000000) := imul_px (-255617339/2000000000) (-6248751/50000000) hp22 hs22 (by norm_num)
  have hS22 : (-5288413/62500000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-234743571/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1822720491/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1217103871/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp244 rp245 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt243.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt243.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt243.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt243.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (17106361/100000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1734801421/10000000000) := imul_nn (17106361/100000000) (1734801421/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-58892379/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-17032669/625000000) := imul_px (-58892379/2000000000) (-17032669/625000000) hp23 hs23 (by norm_num)
  have hS23 : (43224501/500000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (30001157/200000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1058591193/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-59585063/400000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-41749657/625000000) (-381591297/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-14795853639/5000000000) (-10407747393/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (393446303/100000000) (39900432683/10000000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (908492851/1000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (93516733/50000000) := iadd (908492851/1000000000) (93516733/50000000) (iadd (-3025970179/1000000000) (-21197086083/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12080066109/10000000000) (655193801/312500000) hT hS23 (by norm_num)
  have f2 := imul_nx (8219131/125000000) (471403891/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-1354524717/2000000000) (-391751387/625000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (17405280519/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (27081294737/10000000000) := isub (17405280519/10000000000) (27081294737/10000000000) (isub (11137258327/10000000000) (1269291947/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-386264379/5000000000) (-377542733/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-823134583/2000000000) (-1904066099/5000000000) hT hi23 (by norm_num)
  have hY := iadd (-4888201673/10000000000) (-17825069/39062500) u1 u2 (by norm_num)
  have v1 := imul_nn (23903800737/10000000000) (24247195789/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (15036653/1250000000) (131127563/10000000000) hM hi23 (by norm_num)
  have hYI := isub (11886336587/5000000000) (4825380513/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-19560328497/100000000) (-1955072565077/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1910457611/1250000000) (8189606667/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-339332856719/10000000000) (-167220885397/5000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-24115271/500000000) (-416514459/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-339815162139/10000000000) (-334858285253/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (522895641/2000000000) (2841468257/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (10656033239/2000000000) (57597713961/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-13745808939/2500000000) (-25219348969/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5067661493/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (19934192781/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5142614613/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (3002441849/2000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5067661493/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5142614613/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (71/128) (143/256) (114499/8192) (1473523/8388608) (5067661493/5000000000) (5142614613/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp181 rp182 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6573440833/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3275399817/5000000000) := imul_px (-6573440833/10000000000) (-3275399817/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1789825359/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1767059239/10000000000) := imul_px (-1789825359/10000000000) (-1767059239/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3426559167/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1724600183/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1789825359/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1767059239/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp184 rp185 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5108882973/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5079727533/10000000000) := imul_px (-5108882973/10000000000) (-5079727533/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (115736991/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (117480207/625000000) := imul_nn (115736991/625000000) (117480207/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-841161903/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1630527167/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (61966497/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (112624073/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp187 rp188 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3974773783/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (40073419/100000000) := imul_nn (3974773783/10000000000) (40073419/100000000) hp4 hc4 (by norm_num)
  have hi4 : (579095277/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (18781951/80000000) := imul_nn (579095277/2500000000) (18781951/80000000) hp4 hs4 (by norm_num)
  have hS4 : (2292449977/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2376814733/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (475669521/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (615091987/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp190 rp191 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-28696123/80000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-222090867/625000000) := imul_px (-28696123/80000000) (-222090867/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1996255849/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1963785017/10000000000) := imul_px (-1996255849/10000000000) (-1963785017/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-647282699/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1176639139/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (95522939/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (496582931/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp193 rp194 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1830457523/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3688590799/10000000000) := imul_nn (1830457523/5000000000) (3688590799/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-330650111/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-76517153/2500000000) := imul_px (-330650111/10000000000) (-76517153/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (147896853/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (125597583/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10288329/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (190514319/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp196 rp197 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1631584069/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-799958131/5000000000) := imul_px (-1631584069/10000000000) (-799958131/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (591638701/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (598269571/2000000000) := imul_nn (591638701/2000000000) (598269571/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (734765579/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (456017699/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (60192703/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1590931087/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp199 rp200 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2221288997/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-218725181/1000000000) := imul_px (-2221288997/10000000000) (-218725181/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2257161903/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2223091169/10000000000) := imul_px (-2257161903/10000000000) (-2223091169/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-743261709/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-318804103/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (752473247/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (191754201/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp202 rp203 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2231117049/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1132504009/5000000000) := imul_nn (2231117049/10000000000) (1132504009/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1916633379/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-941531013/5000000000) := imul_px (-1916633379/10000000000) (-941531013/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (744593631/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (494895803/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-291040033/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-924291021/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp205 rp206 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (123396281/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (62724673/312500000) := imul_nn (123396281/625000000) (62724673/312500000) hp10 hc10 (by norm_num)
  have hi10 : (1917846771/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (975311561/5000000000) := imul_nn (1917846771/10000000000) (975311561/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2718934127/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1498490571/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (753686639/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1026332101/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp208 rp209 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1351495117/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-660032829/5000000000) := imul_px (-1351495117/10000000000) (-660032829/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (562986371/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2284345751/10000000000) := imul_nn (562986371/2500000000) (2284345751/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (136743901/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (419228871/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3005632123/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (827669463/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp211 rp212 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-620540757/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-38349503/156250000) := imul_px (-620540757/2500000000) (-38349503/156250000) hp12 hc12 (by norm_num)
  have hi12 : (-228103851/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-43068567/1000000000) := imul_px (-228103851/5000000000) (-43068567/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-557362009/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-194363177/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2549424421/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1439996091/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-331002903/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-127135029/2000000000) := imul_px (-331002903/5000000000) (-127135029/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1161724873/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2294720321/10000000000) := imul_px (-1161724873/5000000000) (-2294720321/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-55522807/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1413127853/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (9038987/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (585271861/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp217 rp218 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (196588153/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (802167299/5000000000) := imul_nn (196588153/1250000000) (802167299/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1681401291/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-824840793/5000000000) := imul_px (-1681401291/10000000000) (-824840793/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1020123/50000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (38241349/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-181928327/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-42576389/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp220 rp221 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (43497117/200000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2201226267/10000000000) := imul_nn (43497117/200000000) (2201226267/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (165823201/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (71130249/2000000000) := imul_nn (165823201/5000000000) (71130249/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (315333/1600000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (598108253/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-561890107/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-8859481/125000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp223 rp224 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (517316789/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (106347587/1000000000) := imul_nn (517316789/5000000000) (106347587/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (1846473523/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1876500687/10000000000) := imul_nn (1846473523/10000000000) (1876500687/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (751366207/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1727954441/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (722693309/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1167742207/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp226 rp227 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-43203933/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-665136109/10000000000) := imul_px (-43203933/625000000) (-665136109/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1937282091/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (196537119/1000000000) := imul_nn (1937282091/10000000000) (196537119/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (23142019/100000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2790772773/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (13299877/50000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3133113397/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp229 rp230 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1827002999/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-899152851/5000000000) := imul_px (-1827002999/10000000000) (-899152851/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (834285591/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (107677273/1250000000) := imul_nn (834285591/10000000000) (107677273/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (487198901/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (992467071/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3494260991/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3994531581/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp232 rp233 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-928892553/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-915318291/5000000000) := imul_px (-928892553/5000000000) (-915318291/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-310164619/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-595390811/10000000000) := imul_px (-310164619/5000000000) (-595390811/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-274117241/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-838169511/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2873931753/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (339914077/1000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp235 rp236 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-488600227/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-474601969/5000000000) := imul_px (-488600227/5000000000) (-474601969/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-409328447/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1608381299/10000000000) := imul_px (-409328447/2500000000) (-1608381299/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2347786659/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1787373449/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (247323593/2000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1790759471/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp238 rp239 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (257251139/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (279038973/10000000000) := imul_nn (257251139/10000000000) (279038973/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-365815877/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-902350673/5000000000) := imul_px (-365815877/2000000000) (-902350673/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-13065847/62500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-377083619/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-29623071/500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-22307/16000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp241 rp242 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (126580691/1000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (129407221/1000000000) := imul_nn (126580691/1000000000) (129407221/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-252993251/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-247351019/2000000000) := imul_px (-252993251/2000000000) (-247351019/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-82472861/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-107131133/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-74297107/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-125069697/1000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp244 rp245 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (342730311/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (347535011/2000000000) := imul_nn (342730311/2000000000) (347535011/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-55181753/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-254033449/10000000000) := imul_px (-55181753/2000000000) (-254033449/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (177784589/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1523412789/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-53333411/250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1504730419/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp246 rp247 h1 h2
  have hx24r : (363883985520901267499/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181984896487265796709/4096000000000000000) := imul_nn (363883985520901267499/8192000000000000000) (181984896487265796709/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (458363/1048576) (469381/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (453/1024) (5509/1048576) (by norm_num) hx24
  have hc24r : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9059832793/10000000000) := cos_encl2 _ (453/1024) (isub (4507362859/5000000000) (9059832793/10000000000) (imul_nn (2259304223/2500000000) (9037341619/10000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-11245587/5000000000) (11245587/5000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4328421387/10000000000) := sin_encl2 _ (453/1024) (iadd (52917521/125000000) (4328421387/10000000000) (imul_nn (535110249/1250000000) (171237643/400000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-5935039/1250000000) (5935039/1250000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4507362859/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9059832793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (52917521/125000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4328421387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (305495487/2000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1554299419/10000000000) := imul_nn (305495487/2000000000) (1554299419/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (717318057/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (185645337/2500000000) := imul_nn (717318057/10000000000) (185645337/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (120820019/500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (192357013/625000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1416018383/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-762149071/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-685271859/5000000000) (-106661423/1000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-9898127523/5000000000) (-166445363/156250000) hT hI24 (by norm_num)
  have e3 := icmul (916486461/250000000) (4662898257/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (3873164919/2500000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (12792034297/5000000000) := iadd (3873164919/2500000000) (12792034297/5000000000) (iadd (-5291699691/2500000000) (-5859558731/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4221731981/1250000000) (43027107951/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (336417363/10000000000) (630570687/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (2151954171/1250000000) (556936011/312500000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (15321332809/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (1273752861/500000000) := isub (15321332809/10000000000) (1273752861/500000000) (isub (33143285161/10000000000) (10672672647/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-692148961/10000000000) (-337119043/5000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (2005180669/2000000000) (2595363509/2500000000) hT hi24 (by norm_num)
  have hY := iadd (583359649/625000000) (194144319/200000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1334340201/625000000) (5432363747/2500000000) hT hr24 (by norm_num)
  have v2 := imul_py (-330680757/10000000000) (-316628673/10000000000) hM hi24 (by norm_num)
  have hYI := isub (21666071889/10000000000) (4412027149/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956954289079/10000000000) (-977996893599/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15287265777/10000000000) (3276615143/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-304169291453/10000000000) (-149386818647/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (548291589/5000000000) (243315329/2000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-12122908331/400000000) (-297557060649/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2335095351/10000000000) (2546420507/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-36329943849/2500000000) (-140306966293/10000000000) hw hi24 (by norm_num)
  have hZI := isub (35660515411/2500000000) (147866195903/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2396678977/2500000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (4971001791/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (299159367/625000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (236803837/156250000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2396678977/2500000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (299159367/625000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (71/128) (143/256) (57263/4096) (2878289/16777216) (2396678977/2500000000) (299159367/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14309/1024) ≤ t) (h4 : t ≤ (114499/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14309/1024) ≤ t ∧ t ≤ (114499/8192) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp248 rp249 h1 h2
  have hx2r : (4959121503309465663/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39682329513517466083/4096000000000000000) := imul_nn (4959121503309465663/512000000000000000) (39682329513517466083/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1783941/524288) (1785211/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6971/2048) (635/524288) (by norm_num) hx2
  have hc2r : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655032621/10000000000) := cos_encl2 _ (6971/2048) (isub (-37739527/39062500) (-9655032621/10000000000) (imul_py (-9658179309/10000000000) (-150908941/156250000) pt180.1 hd2.1 (by norm_num)) (imul_nx (-3139603/10000000000) (3139603/10000000000) pt180.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-322564281/1250000000) := sin_encl2 _ (6971/2048) (iadd (-2603911477/10000000000) (-322564281/1250000000) (imul_py (-1296106907/5000000000) (-2592211911/10000000000) pt180.2 hd2.1 (by norm_num)) (imul_nx (-11697663/10000000000) (11697663/10000000000) pt180.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-37739527/39062500) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9655032621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2603911477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-322564281/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6559685613/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6537689063/10000000000) := imul_px (-6559685613/10000000000) (-6537689063/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1767961581/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-873668709/5000000000) := imul_px (-1767961581/10000000000) (-873668709/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3440314387/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3462310937/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1767961581/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-873668709/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp250 rp251 h1 h2
  have hx3r : (7860021619269325001/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125790008440311716501/8192000000000000000) := imul_nn (7860021619269325001/512000000000000000) (125790008440311716501/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (182533/65536) (182779/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (1427/512) (123/65536) (by norm_num) hx3
  have hc3r : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4685864301/5000000000) := cos_encl2 _ (1427/512) (isub (-9384774301/10000000000) (-4685864301/5000000000) (imul_py (-9378259711/10000000000) (-1172280399/1250000000) pt183.1 hd3.1 (by norm_num)) (imul_px (-651459/1000000000) (651459/1000000000) pt183.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3488659579/10000000000) := sin_encl2 _ (1427/512) (iadd (863362661/2500000000) (3488659579/10000000000) (imul_nn (1735526027/5000000000) (3471058169/10000000000) pt183.2 hd3.1 (by norm_num)) (imul_nx (-1760141/1000000000) (1760141/1000000000) pt183.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9384774301/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4685864301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (863362661/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3488659579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5080506369/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5051715631/10000000000) := imul_px (-5080506369/10000000000) (-5051715631/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1861540313/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (944303861/5000000000) := imul_nn (1861540313/10000000000) (944303861/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-820095991/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-794702347/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (23394683/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4414697/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp252 rp253 h1 h2
  have hx4r : (9918243006625585011/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7936465902698409461/409600000000000000) := imul_nn (9918243006625585011/512000000000000000) (7936465902698409461/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (547367/1048576) (552409/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (537/1024) (2521/1048576) (by norm_num) hx4
  have hc4r : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4334106381/5000000000) := cos_encl2 _ (537/1024) (isub (8644111671/10000000000) (4334106381/5000000000) (imul_nn (8656149707/10000000000) (4328087363/5000000000) pt186.1 hd4.1 (by norm_num)) (imul_px (-3009509/2500000000) (3009509/2500000000) pt186.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2513935109/5000000000) := sin_encl2 _ (537/1024) (iadd (4986233169/10000000000) (2513935109/5000000000) (imul_nn (5007044457/10000000000) (500705893/1000000000) pt186.2 hd4.1 (by norm_num)) (imul_px (-2601411/1250000000) (2601411/1250000000) pt186.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8644111671/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4334106381/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4986233169/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2513935109/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (990835353/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3995975003/10000000000) := imul_nn (990835353/2500000000) (3995975003/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2286197259/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1158903471/5000000000) := imul_nn (2286197259/10000000000) (1158903471/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (232314943/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2406570309/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2379775991/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1229538623/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp254 rp255 h1 h2
  have hx5r : (23029447089006186603/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18427903153589392001/819200000000000000) := imul_nn (23029447089006186603/1024000000000000000) (18427903153589392001/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3816511/1048576) (3822529/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1865/512) (3009/1048576) (by norm_num) hx5
  have hc5r : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8757278207/10000000000) := cos_encl2 _ (1865/512) (isub (-1098109899/1250000000) (-8757278207/10000000000) (imul_py (-8771096757/10000000000) (-4385530321/5000000000) pt189.1 hd5.1 (by norm_num)) (imul_nx (-2756487/2000000000) (2756487/2000000000) pt189.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1194428003/2500000000) := sin_encl2 _ (1865/512) (iadd (-193122839/400000000) (-1194428003/2500000000) (imul_py (-2401450691/5000000000) (-960576321/2000000000) pt189.2 hd5.1 (by norm_num)) (imul_nx (-25169593/10000000000) (25169593/10000000000) pt189.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1098109899/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8757278207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-193122839/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1194428003/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-223447597/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-141663617/400000000) := imul_px (-223447597/625000000) (-141663617/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-1964868651/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1932187001/10000000000) := imul_px (-1964868651/10000000000) (-1932187001/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-626006061/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-283755029/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (20745367/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (105378049/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp256 rp257 h1 h2
  have hx6r : (25638286245170874389/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41030933493448994711/1638400000000000000) := imul_nn (25638286245170874389/1024000000000000000) (41030933493448994711/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3244205/524288) (3247443/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12679/2048) (1619/524288) (by norm_num) hx6
  have hc6r : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4980154527/5000000000) := cos_encl2 _ (12679/2048) (isub (9954571231/10000000000) (4980154527/5000000000) (imul_nn (2489354101/2500000000) (9957463881/10000000000) pt192.1 hd6.1 (by norm_num)) (imul_nx (-2845173/10000000000) (2845173/10000000000) pt192.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-178122353/2000000000) := sin_encl2 _ (12679/2048) (iadd (-190422681/2000000000) (-178122353/2000000000) (imul_py (-460682391/5000000000) (-230340097/2500000000) pt192.2 hd6.1 (by norm_num)) (imul_px (-30748623/10000000000) (30748623/10000000000) pt192.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9954571231/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4980154527/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-190422681/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-178122353/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3633392487/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3661023953/10000000000) := imul_nn (3633392487/10000000000) (3661023953/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-349960023/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-162535483/5000000000) := imul_px (-349960023/10000000000) (-162535483/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (476276073/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2526003837/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (64947317/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (201819279/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp258 rp259 h1 h2
  have hx7r : (27844028322819109111/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55701191539196575449/2048000000000000000) := imul_nn (27844028322819109111/1024000000000000000) (55701191539196575449/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (539673/262144) (541415/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (4223/2048) (871/262144) (by norm_num) hx7
  have hc7r : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4687655791/10000000000) := cos_encl2 _ (4223/2048) (isub (-4746276583/10000000000) (-4687655791/10000000000) (imul_py (-2358489603/5000000000) (-294809573/625000000) pt195.1 hd7.1 (by norm_num)) (imul_px (-29297377/10000000000) (29297377/10000000000) pt195.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2208318691/2500000000) := sin_encl2 _ (4223/2048) (iadd (8801880807/10000000000) (2208318691/2500000000) (imul_nn (8817553449/10000000000) (4408801061/5000000000) pt195.2 hd7.1 (by norm_num)) (imul_nx (-7836321/5000000000) (7836321/5000000000) pt195.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4746276583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4687655791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8801880807/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2208318691/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1600614421/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1568873399/10000000000) := imul_px (-1600614421/10000000000) (-1568873399/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (589165983/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (744724139/2500000000) := imul_nn (589165983/2000000000) (744724139/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (97595743/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (478565219/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (188173577/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (636143167/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp260 rp261 h1 h2
  have hx8r : (29754729019883394409/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238093977080901560773/8192000000000000000) := imul_nn (29754729019883394409/1024000000000000000) (238093977080901560773/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2057625/524288) (2061415/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (8045/2048) (1895/524288) (by norm_num) hx8
  have hc8r : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1407343317/2000000000) := cos_encl2 _ (8045/2048) (isub (-221498167/312500000) (-1407343317/2000000000) (imul_py (-7062352031/10000000000) (-3531152949/5000000000) pt198.1 hd8.1 (by norm_num)) (imul_nx (-25589313/10000000000) (25589313/10000000000) pt198.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705420027/1000000000) := sin_encl2 _ (8045/2048) (iadd (-7105299211/10000000000) (-705420027/1000000000) (imul_py (-110621451/156250000) (-7079726617/10000000000) pt198.2 hd8.1 (by norm_num)) (imul_nx (-25526347/10000000000) (25526347/10000000000) pt198.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-221498167/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1407343317/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7105299211/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-705420027/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2218502571/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2184649447/10000000000) := imul_px (-2218502571/10000000000) (-2184649447/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2223935527/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-547519377/2500000000) := imul_px (-2223935527/10000000000) (-547519377/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1437736627/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1227519009/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (157368341/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (990638327/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp262 rp263 h1 h2
  have hx9r : (7860021619272644689/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251580016880521872389/8192000000000000000) := imul_nn (7860021619272644689/256000000000000000) (251580016880521872389/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (182533/32768) (182779/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (1427/256) (123/32768) (by norm_num) hx9
  have hc9r : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522957849/2000000000) := cos_encl2 _ (1427/256) (isub (3782929679/5000000000) (1522957849/2000000000) (imul_nn (1897574391/2500000000) (7590351039/10000000000) pt201.1 hd9.1 (by norm_num)) (imul_nx (-12219103/5000000000) (12219103/5000000000) pt201.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6481959513/10000000000) := sin_encl2 _ (1427/256) (iadd (-6538988609/10000000000) (-6481959513/10000000000) (imul_py (-1302099399/2000000000) (-6510451127/10000000000) pt201.2 hd9.1 (by norm_num)) (imul_px (-14245807/5000000000) (14245807/5000000000) pt201.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3782929679/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1522957849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6538988609/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6481959513/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (87933951/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2231640553/10000000000) := imul_nn (87933951/400000000) (2231640553/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-14971557/78125000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-94170451/500000000) := imul_px (-14971557/78125000) (-94170451/500000000) hp9 hs9 (by norm_num)
  have hS9 : (190153037/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (125515193/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1129517591/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-892770693/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (3294769009563841099/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131821845281413703031/4096000000000000000) := imul_nn (3294769009563841099/102400000000000000) (131821845281413703031/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (796099/1048576) (804413/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1563/2048) (4157/1048576) (by norm_num) hx10
  have hc10r : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1450758813/2000000000) := cos_encl2 _ (1563/2048) (isub (1799732763/2500000000) (1450758813/2000000000) (imul_nn (1806583541/2500000000) (7226390953/10000000000) pt204.1 hd10.1 (by norm_num)) (imul_px (-3425389/1250000000) (3425389/1250000000) pt204.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3470451907/5000000000) := sin_encl2 _ (1563/2048) (iadd (860444067/1250000000) (3470451907/5000000000) (imul_nn (1382440203/2000000000) (1382451067/2000000000) pt204.2 hd10.1 (by norm_num)) (imul_px (-28648479/10000000000) (28648479/10000000000) pt204.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1799732763/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1450758813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (860444067/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3470451907/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (78854729/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (200434143/1000000000) := imul_nn (78854729/400000000) (200434143/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (377000881/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (958942379/5000000000) := imul_nn (377000881/2000000000) (958942379/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2731980373/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1504231487/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (377743407/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (205022813/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp266 rp267 h1 h2
  have hx11r : (17155741729229241553/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274556610840242814237/8192000000000000000) := imul_nn (17155741729229241553/512000000000000000) (274556610840242814237/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2192717/1048576) (2201267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4291/2048) (4275/1048576) (by norm_num) hx11
  have hc11r : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2485882553/5000000000) := cos_encl2 _ (4291/2048) (isub (-157574633/312500000) (-2485882553/5000000000) (imul_py (-312943593/625000000) (-2503527937/5000000000) pt207.1 hd11.1 (by norm_num)) (imul_px (-2205673/625000000) (2205673/625000000) pt207.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8676566147/10000000000) := sin_encl2 _ (4291/2048) (iadd (2158916689/2500000000) (8676566147/10000000000) (imul_nn (8656080481/10000000000) (4328076211/5000000000) pt207.2 hd11.1 (by norm_num)) (imul_nx (-816549/400000000) (816549/400000000) pt207.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-157574633/312500000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2485882553/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2158916689/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8676566147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-660527827/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1290407879/10000000000) := imul_px (-660527827/5000000000) (-1290407879/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (280170427/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (71036693/312500000) := imul_nn (280170427/1250000000) (71036693/312500000) hp11 hs11 (by norm_num)
  have hS11 : (1410924719/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (343611019/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (299685023/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3298288241/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp268 rp269 h1 h2
  have hx12r : (35556529251803084467/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284519326494178459607/8192000000000000000) := imul_nn (35556529251803084467/1024000000000000000) (284519326494178459607/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3467895/1048576) (3476873/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3391/1024) (4489/1048576) (by norm_num) hx12
  have hc12r : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924317289/5000000000) := cos_encl2 _ (3391/1024) (isub (-4931602299/5000000000) (-4924317289/5000000000) (imul_py (-9855964747/10000000000) (-9855874429/10000000000) pt210.1 hd12.1 (by norm_num)) (imul_nx (-7239851/10000000000) (7239851/10000000000) pt210.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-824465993/5000000000) := sin_encl2 _ (3391/1024) (iadd (-1733335123/10000000000) (-824465993/5000000000) (imul_py (-211392663/1250000000) (-338225161/2000000000) pt210.2 hd12.1 (by norm_num)) (imul_nx (-42193819/10000000000) (42193819/10000000000) pt210.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4931602299/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924317289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1733335123/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-824465993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-307683621/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2434088313/10000000000) := imul_px (-307683621/1250000000) (-2434088313/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-216286227/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-407533251/10000000000) := imul_px (-216286227/5000000000) (-407533251/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1050544249/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-358016609/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (160267361/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (289075499/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp270 rp271 h1 h2
  have hx13r : (36701860355903711091/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29368413648009077257/819200000000000000) := imul_nn (36701860355903711091/1024000000000000000) (29368413648009077257/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2320357/524288) (2325019/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (9073/2048) (2331/524288) (by norm_num) hx13
  have hc13r : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2742090733/10000000000) := cos_encl2 _ (9073/2048) (isub (-2827521283/10000000000) (-2742090733/10000000000) (imul_py (-2784819771/10000000000) (-556958449/2000000000) pt213.1 hd13.1 (by norm_num)) (imul_nx (-5337689/1250000000) (5337689/1250000000) pt213.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959193823/1000000000) := sin_encl2 _ (9073/2048) (iadd (-4808397971/5000000000) (-959193823/1000000000) (imul_py (-192088291/200000000) (-4802159811/5000000000) pt213.2 hd13.1 (by norm_num)) (imul_nx (-773837/625000000) (773837/625000000) pt213.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2827521283/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2742090733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4808397971/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-959193823/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-674783303/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-40491929/625000000) := imul_px (-674783303/10000000000) (-40491929/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-573758133/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-453255411/2000000000) := imul_px (-573758133/2500000000) (-453255411/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-26958243/156250000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-681952041/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (67311311/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (124895587/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp272 rp273 h1 h2
  have hx14r : (472028391618141311/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37771178147964973481/1024000000000000000) := imul_nn (472028391618141311/12800000000000000) (37771178147964973481/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5726575/1048576) (5736081/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5597/1024) (4753/1048576) (by norm_num) hx14
  have hc14r : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (343725699/500000000) := cos_encl2 _ (5597/1024) (isub (6808323931/10000000000) (343725699/500000000) (imul_nn (6841383813/10000000000) (3420727049/5000000000) pt216.1 hd14.1 (by norm_num)) (imul_nx (-16529941/5000000000) (16529941/5000000000) pt216.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3631185201/5000000000) := sin_encl2 _ (5597/1024) (iadd (-7324467411/10000000000) (-3631185201/5000000000) (imul_py (-7293456371/10000000000) (-3646690721/5000000000) pt216.2 hd14.1 (by norm_num)) (imul_px (-193819/62500000) (193819/62500000) pt216.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (6808323931/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (343725699/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7324467411/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3631185201/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1542918321/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (787031981/5000000000) := imul_nn (1542918321/10000000000) (787031981/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-104818139/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-411453849/2500000000) := imul_px (-104818139/625000000) (-411453849/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-182409231/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (5253997/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-70392249/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1021337461/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp274 rp275 h1 h2
  have hx15r : (38749490327558086739/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211207187406657441/32000000000000000) := imul_nn (38749490327558086739/1024000000000000000) (1211207187406657441/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (74369/524288) (79231/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (75/512) (2431/524288) (by norm_num) hx15
  have hc15r : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9899671221/10000000000) := cos_encl2 _ (75/512) (isub (9886029129/10000000000) (9899671221/10000000000) (imul_nn (9892797001/10000000000) (9892903349/10000000000) pt219.1 hd15.1 (by norm_num)) (imul_px (-26437/39062500) (26437/39062500) pt219.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1505481743/10000000000) := sin_encl2 _ (75/512) (iadd (1413723923/10000000000) (1505481743/10000000000) (imul_nn (1459594987/10000000000) (1459610679/10000000000) pt219.2 hd15.1 (by norm_num)) (imul_px (-5733883/1250000000) (5733883/1250000000) pt219.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9886029129/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9899671221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1413723923/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1505481743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2155114229/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2181041143/10000000000) := imul_nn (2155114229/10000000000) (2181041143/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (308186077/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (165839731/5000000000) := imul_nn (308186077/10000000000) (165839731/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (986352499/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2391201023/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1099658903/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-689657999/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp276 rp277 h1 h2
  have hx16r : (19836486013257795089/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79364659026958790331/2048000000000000000) := imul_nn (19836486013257795089/512000000000000000) (79364659026958790331/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1094735/1048576) (1104817/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (537/512) (5041/1048576) (by norm_num) hx16
  have hc16r : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5027545247/10000000000) := cos_encl2 _ (537/512) (isub (4944141487/10000000000) (5027545247/10000000000) (imul_nn (2492907279/5000000000) (311617011/625000000) pt222.1 hd16.1 (by norm_num)) (imul_px (-41673071/10000000000) (41673071/10000000000) pt222.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4346182417/5000000000) := sin_encl2 _ (537/512) (iadd (345773031/400000000) (4346182417/5000000000) (imul_nn (4334147609/5000000000) (8668395391/10000000000) pt222.2 hd16.1 (by norm_num)) (imul_px (-23969443/10000000000) (23969443/10000000000) pt222.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4944141487/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (5027545247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (345773031/400000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4346182417/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (207875413/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (106842097/1000000000) := imul_nn (207875413/2000000000) (106842097/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (908622253/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (461811103/2500000000) := imul_nn (908622253/5000000000) (461811103/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (3012082063/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3459621993/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (717585603/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1157586413/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp278 rp279 h1 h2
  have hx17r : (10135112435021736071/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324400094681195152389/8192000000000000000) := imul_nn (10135112435021736071/256000000000000000) (324400094681195152389/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (247879/131072) (249145/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (3883/2048) (633/131072) (by norm_num) hx17
  have hc17r : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3149180801/10000000000) := cos_encl2 _ (3883/2048) (isub (-648148743/2000000000) (-3149180801/10000000000) (imul_py (-399372611/1250000000) (-798735907/2500000000) pt225.1 hd17.1 (by norm_num)) (imul_px (-45762827/10000000000) (45762827/10000000000) pt225.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1898259813/2000000000) := sin_encl2 _ (3883/2048) (iadd (4730164417/5000000000) (1898259813/2000000000) (imul_nn (9475758697/10000000000) (4737934601/5000000000) pt225.2 hd17.1 (by norm_num)) (imul_nx (-15429863/10000000000) (15429863/10000000000) pt225.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-648148743/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3149180801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4730164417/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1898259813/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-133153891/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-12796753/200000000) := imul_px (-133153891/2000000000) (-12796753/200000000) hp17 hc17 (by norm_num)
  have hi17 : (1922110847/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1949866313/10000000000) := imul_nn (1922110847/10000000000) (1949866313/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (73322269/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2819784343/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (52793929/200000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1553726363/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp280 rp281 h1 h2
  have hx18r : (5169791185465345027/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16547233795372773647/409600000000000000) := imul_nn (5169791185465345027/128000000000000000) (16547233795372773647/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2820541/1048576) (2830915/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5519/2048) (5187/1048576) (by norm_num) hx18
  have hc18r : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8996997411/10000000000) := cos_encl2 _ (5519/2048) (isub (-9039852601/10000000000) (-8996997411/10000000000) (imul_py (-9018480177/10000000000) (-1803673967/2000000000) pt228.1 hd18.1 (by norm_num)) (imul_px (-2671553/1250000000) (2671553/1250000000) pt228.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4365145941/10000000000) := sin_encl2 _ (5519/2048) (iadd (267241843/625000000) (4365145941/10000000000) (imul_nn (4320481283/10000000000) (2160267073/5000000000) pt228.2 hd18.1 (by norm_num)) (imul_nx (-8922359/2000000000) (8922359/2000000000) pt228.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9039852601/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8996997411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (267241843/625000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4365145941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1798764721/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-221266939/1250000000) := imul_px (-1798764721/10000000000) (-221266939/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (210316511/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (868583911/10000000000) := imul_nn (210316511/2500000000) (868583911/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (547547887/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1049648831/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1740481247/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3976036637/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp282 rp283 h1 h2
  have hx19r : (42131977352879125191/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42141914834460100583/1024000000000000000) := imul_nn (42131977352879125191/1024000000000000000) (42141914834460100583/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1806319/524288) (1811473/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3533/1024) (2577/524288) (by norm_num) hx19
  have hc19r : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2378136271/2500000000) := cos_encl2 _ (3533/1024) (isub (-9542518043/10000000000) (-2378136271/2500000000) (imul_py (-952758911/1000000000) (-9527474017/10000000000) pt231.1 hd19.1 (by norm_num)) (imul_nx (-14928933/10000000000) (14928933/10000000000) pt231.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2990408989/10000000000) := sin_encl2 _ (3533/1024) (iadd (-1542053203/5000000000) (-2990408989/10000000000) (imul_py (-3037276043/10000000000) (-379654919/1250000000) pt231.2 hd19.1 (by norm_num)) (imul_nx (-46830363/10000000000) (46830363/10000000000) pt231.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9542518043/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2378136271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-1542053203/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2990408989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-230287069/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-907752567/5000000000) := imul_px (-230287069/1250000000) (-907752567/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-595423407/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-285365421/5000000000) := imul_px (-595423407/10000000000) (-285365421/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-258949733/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-765856303/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2885539087/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (681061159/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp284 rp285 h1 h2
  have hx20r : (42865933102270578141/1024000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343008349589761006613/8192000000000000000) := imul_nn (42865933102270578141/1024000000000000000) (343008349589761006613/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2182061/524288) (2187347/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (4267/1024) (2643/524288) (by norm_num) hx20
  have hc20r : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-643051253/1250000000) := cos_encl2 _ (4267/1024) (isub (-5230671223/10000000000) (-643051253/1250000000) (imul_py (-2593786791/5000000000) (-1037501533/2000000000) pt234.1 hd20.1 (by norm_num)) (imul_nx (-43097641/10000000000) (43097641/10000000000) pt234.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8522955363/10000000000) := sin_encl2 _ (4267/1024) (iadd (-8575366383/10000000000) (-8522955363/10000000000) (imul_py (-8549215189/10000000000) (-8549106557/10000000000) pt234.2 hd20.1 (by norm_num)) (imul_nx (-13075597/5000000000) (13075597/5000000000) pt234.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5230671223/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-643051253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8575366383/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8522955363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-981319839/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-953906743/10000000000) := imul_px (-981319839/10000000000) (-953906743/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1608814013/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1580376477/10000000000) := imul_px (-1608814013/10000000000) (-1580376477/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-284508563/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-859881523/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (638362537/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (912464659/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp286 rp287 h1 h2
  have hx21r : (43564071561370980629/1024000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2178717341231230723/51200000000000000) := imul_nn (43564071561370980629/1024000000000000000) (2178717341231230723/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5079221/1048576) (5090123/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9931/2048) (5451/1048576) (by norm_num) hx21
  have hc21r : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (176820527/1250000000) := cos_encl2 _ (9931/2048) (isub (1311546599/10000000000) (176820527/1250000000) (imul_nn (681523099/5000000000) (1363064617/10000000000) pt237.1 hd21.1 (by norm_num)) (imul_nx (-51499599/10000000000) (51499599/10000000000) pt237.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2474861867/2500000000) := sin_encl2 _ (9931/2048) (iadd (-1982750611/2000000000) (-2474861867/2500000000) (imul_py (-1238333399/1250000000) (-9906533331/10000000000) pt237.2 hd21.1 (by norm_num)) (imul_px (-7085863/10000000000) (7085863/10000000000) pt237.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1311546599/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (176820527/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1982750611/2000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2474861867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (59152769/2500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (129124771/5000000000) := imul_nn (59152769/2500000000) (129124771/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-226237713/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-446480309/2500000000) := imul_px (-226237713/1250000000) (-446480309/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-509864357/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-45672297/312500000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-53317663/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (19504041/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp288 rp289 h1 h2
  have hx22r : (44229726465090650257/1024000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (353921269867176529287/8192000000000000000) := imul_nn (44229726465090650257/1024000000000000000) (353921269867176529287/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5760741/1048576) (5771547/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5631/1024) (5403/1048576) (by norm_num) hx22
  have hc22r : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7116194359/10000000000) := cos_encl2 _ (5631/1024) (isub (70433203/100000000) (7116194359/10000000000) (imul_nn (55310237/78125000) (7079804323/10000000000) pt240.1 hd22.1 (by norm_num)) (imul_nx (-9097509/2500000000) (9097509/2500000000) pt240.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3512873307/5000000000) := sin_encl2 _ (5631/1024) (iadd (-7098800619/10000000000) (-3512873307/5000000000) (imul_py (-3531160247/5000000000) (-7062226739/10000000000) pt240.2 hd22.1 (by norm_num)) (imul_px (-291841/80000000) (291841/80000000) pt240.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (70433203/100000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7116194359/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7098800619/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-3512873307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (618919657/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1265841301/10000000000) := imul_nn (618919657/5000000000) (1265841301/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1262747271/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1234750799/10000000000) := imul_px (-1262747271/10000000000) (-1234750799/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-400809057/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-195672203/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1795923901/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1195742717/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1455585/8388608) := rpow_mid 23 (by norm_num) rp290 rp291 h1 h2
  have hx23r : (22432893367858349827/512000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359010952229774451453/8192000000000000000) := imul_nn (22432893367858349827/512000000000000000) (359010952229774451453/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6411789/1048576) (6423027/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6267/1024) (5619/1048576) (by norm_num) hx23
  have hc23r : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9876037953/10000000000) := cos_encl2 _ (6267/1024) (isub (4929248489/5000000000) (9876037953/10000000000) (imul_nn (2466799157/2500000000) (9867338303/10000000000) pt243.1 hd23.1 (by norm_num)) (imul_nx (-173993/200000000) (173993/200000000) pt243.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1570564457/10000000000) := sin_encl2 _ (6267/1024) (iadd (-838169951/5000000000) (-1570564457/10000000000) (imul_py (-324692767/2000000000) (-405860131/2500000000) pt243.2 hd23.1 (by norm_num)) (imul_px (-52876067/10000000000) (52876067/10000000000) pt243.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (4929248489/5000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9876037953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-838169951/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-1570564457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (844906149/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (107105171/625000000) := imul_nn (844906149/5000000000) (107105171/625000000) hp23 hc23 (by norm_num)
  have hi23 : (-290877249/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-269205249/10000000000) := imul_px (-290877249/10000000000) (-269205249/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (111024273/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1518010533/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-41736023/200000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-732473983/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-670059337/10000000000) (-77716991/2000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-7291767727/2500000000) (-10235322483/5000000000) hT hI23 (by norm_num)
  have e3 := icmul (19432841427/5000000000) (2463418933/625000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (9028552609/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (18555473007/10000000000) := iadd (9028552609/10000000000) (18555473007/10000000000) (iadd (-5967426049/2000000000) (-20859229921/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12411299393/10000000000) (21217125003/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (128182947/2000000000) (921127071/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-6690176727/10000000000) (-6191720727/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (17681893049/10000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (5453277399/2000000000) := isub (17681893049/10000000000) (5453277399/2000000000) (isub (5745086161/5000000000) (5144052567/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-756430271/10000000000) (-9241161/125000000) hM hr23 (by norm_num)
  have u2 := imul_px (-4065570573/10000000000) (-37617753/100000000) hT hi23 (by norm_num)
  have hY := iadd (-1205500211/2500000000) (-225053409/500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11806408287/5000000000) (4790404287/2000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (7361081/625000000) (32098759/2500000000) hM hi23 (by norm_num)
  have hYI := isub (11742210769/5000000000) (23834244139/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-30562941751/156250000) (-1955067987441/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2046918869/1250000000) (17471160889/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-335201188097/10000000000) (-16518489643/500000000) hw hr23 (by norm_num)
  have g2 := imul_px (-254098161/5000000000) (-440833043/10000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-335709384419/10000000000) (-330810625903/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1383563471/5000000000) (74850067/250000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (52631456437/10000000000) (2275856491/400000000) hw hi23 (by norm_num)
  have hZI := isub (-54129285333/10000000000) (-49637453757/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10062748349/10000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (3953576841/2000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5568650379/10000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (767216519/500000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10062748349/10000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5568650379/10000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (143/256) (9/16) (114499/8192) (1455585/8388608) (10062748349/10000000000) (5568650379/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (114499/8192) ≤ t) (h4 : t ≤ (57263/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114499/8192) ≤ t ∧ t ≤ (57263/4096) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp248 rp249 h1 h2
  have hx2r : (39682329513413271993/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19845843500227518671/2048000000000000000) := imul_nn (39682329513413271993/4096000000000000000) (19845843500227518671/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1785139/524288) (1786573/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (109/32) (717/524288) (by norm_num) hx2
  have hc2r : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9648235589/10000000000) := cos_encl2 _ (109/32) (isub (-603462447/625000000) (-9648235589/10000000000) (imul_py (-2412955471/2500000000) (-9651812857/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-894317/2500000000) (894317/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2602583623/10000000000) := sin_encl2 _ (109/32) (iadd (-2628985137/10000000000) (-2602583623/10000000000) (imul_py (-653946401/2500000000) (-653945789/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-13199533/10000000000) (13199533/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-603462447/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9648235589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2628985137/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2602583623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-655566631/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1306617321/2000000000) := imul_px (-655566631/1000000000) (-1306617321/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-223123211/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1762281201/10000000000) := imul_px (-223123211/1250000000) (-1762281201/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (344433369/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (693382679/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-223123211/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1762281201/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp250 rp251 h1 h2
  have hx3r : (62895004220051606911/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62909835486052889737/4096000000000000000) := imul_nn (62895004220051606911/4096000000000000000) (62909835486052889737/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1462017/524288) (1464063/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5715/2048) (1023/524288) (by norm_num) hx3
  have hc3r : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1172917599/1250000000) := cos_encl2 _ (5715/2048) (isub (-9396779081/10000000000) (-1172917599/1250000000) (imul_py (-75120551/80000000) (-4695025499/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3355103/5000000000) (3355103/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1728652713/5000000000) := sin_encl2 _ (5715/2048) (iadd (171032737/500000000) (1728652713/5000000000) (imul_nn (3438976809/10000000000) (3438983357/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-18322069/10000000000) (18322069/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9396779081/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1172917599/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (171032737/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1728652713/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-317937827/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3951543/7812500) := imul_px (-317937827/625000000) (-3951543/7812500) hp3 hc3 (by norm_num)
  have hi3 : (921931041/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (374326791/2000000000) := imul_nn (921931041/5000000000) (374326791/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-821335771/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-318212329/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (29438197/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (54676377/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp252 rp253 h1 h2
  have hx4r : (79364659026879786021/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3969168700042961257/204800000000000000) := imul_nn (79364659026879786021/4096000000000000000) (3969168700042961257/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (138009/262144) (139239/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (1083/2048) (615/262144) (by norm_num) hx4
  have hc4r : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (432296171/500000000) := cos_encl2 _ (1083/2048) (isub (862222789/1000000000) (432296171/500000000) (imul_nn (4317031887/5000000000) (539630471/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2958971/2500000000) (2958971/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1013061239/2000000000) := sin_encl2 _ (1083/2048) (iadd (10049561/20000000) (1013061239/2000000000) (imul_nn (1009007281/2000000000) (504505029/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4051181/2000000000) (4051181/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (862222789/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (432296171/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (10049561/20000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1013061239/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3953307657/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3985699799/10000000000) := imul_nn (3953307657/10000000000) (3985699799/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1151935641/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (116753231/500000000) := imul_nn (1151935641/5000000000) (116753231/500000000) hp4 hs4 (by norm_num)
  have hS4 : (462127223/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1197319077/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (590686919/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1222208687/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp254 rp255 h1 h2
  have hx5r : (184279031535685188333/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9216124317976483237/409600000000000000) := imul_nn (184279031535685188333/8192000000000000000) (9216124317976483237/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3822213/1048576) (3828091/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7471/2048) (2939/1048576) (by norm_num) hx5
  have hc5r : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182886381/2500000000) := cos_encl2 _ (7471/2048) (isub (-4379383593/5000000000) (-2182886381/2500000000) (imul_py (-8745173531/10000000000) (-8745139179/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2718731/2000000000) (2718731/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150794119/312500000) := sin_encl2 _ (7471/2048) (iadd (-243722683/500000000) (-150794119/312500000) (imul_py (-242497113/500000000) (-606240401/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-122557/50000000) (122557/50000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4379383593/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2182886381/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-243722683/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-150794119/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3564534811/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-706236739/2000000000) := imul_px (-3564534811/10000000000) (-706236739/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-991872451/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1951477599/10000000000) := imul_px (-991872451/5000000000) (-1951477599/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-156737337/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1136545541/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (189501387/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (19717591/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp256 rp257 h1 h2
  have hx6r : (205154667467036127379/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20520304497291415507/819200000000000000) := imul_nn (205154667467036127379/8192000000000000000) (20520304497291415507/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6494603/1048576) (6500981/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12691/2048) (3189/1048576) (by norm_num) hx6
  have hc6r : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9965316171/10000000000) := cos_encl2 _ (12691/2048) (isub (4980010419/5000000000) (9965316171/10000000000) (imul_nn (9962645467/10000000000) (4981345771/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2624629/10000000000) (2624629/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832701583/10000000000) := sin_encl2 _ (12691/2048) (iadd (-446651997/5000000000) (-832701583/10000000000) (imul_py (-172600957/2000000000) (-107875099/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30299209/10000000000) (30299209/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4980010419/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9965316171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-446651997/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-832701583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3635381579/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (5860583/16000000) := imul_nn (3635381579/10000000000) (5860583/16000000) hp6 hc6 (by norm_num)
  have hi6 : (-328343961/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-303933901/10000000000) := imul_px (-328343961/10000000000) (-303933901/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2381482883/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1263159417/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (50658813/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (94502937/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp258 rp259 h1 h2
  have hx7r : (222804766156577341121/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27857163216351352413/1024000000000000000) := imul_nn (222804766156577341121/8192000000000000000) (27857163216351352413/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2165417/1048576) (2172247/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1059/512) (3415/1048576) (by norm_num) hx7
  have hc7r : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4744210539/10000000000) := cos_encl2 _ (1059/512) (isub (-4801473963/10000000000) (-4744210539/10000000000) (imul_py (-1193213727/2500000000) (-2386414797/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-5723811/2000000000) (5723811/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4401513571/5000000000) := sin_encl2 _ (1059/512) (iadd (8771892089/10000000000) (4401513571/5000000000) (imul_nn (8787436313/10000000000) (4393741459/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-485757/312500000) (485757/312500000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-4801473963/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4744210539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8771892089/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4401513571/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-809614477/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-49618789/312500000) := imul_px (-809614477/5000000000) (-49618789/312500000) hp7 hc7 (by norm_num)
  have hi7 : (587158647/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (118747839/400000000) := imul_nn (587158647/2000000000) (118747839/400000000) hp7 hs7 (by norm_num)
  have hS7 : (762253929/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (469258793/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (186653253/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3157701849/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp260 rp261 h1 h2
  have hx8r : (238093977080692485599/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119075061001263470201/4096000000000000000) := imul_nn (238093977080692485599/8192000000000000000) (119075061001263470201/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1030609/262144) (1032495/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8059/2048) (943/262144) (by norm_num) hx8
  have hc8r : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6988104277/10000000000) := cos_encl2 _ (8059/2048) (isub (-7039431363/10000000000) (-6988104277/10000000000) (imul_py (-7013790511/10000000000) (-7013745129/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6410213/2500000000) (6410213/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3551304161/5000000000) := sin_encl2 _ (8059/2048) (iadd (-1788278823/2500000000) (-3551304161/5000000000) (imul_py (-7127884867/10000000000) (-7127838747/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1009217/400000000) (1009217/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7039431363/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6988104277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1788278823/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3551304161/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-440663821/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-108477853/500000000) := imul_px (-440663821/2000000000) (-108477853/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-559725451/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2205106481/10000000000) := imul_px (-559725451/2500000000) (-2205106481/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-180133147/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-615519737/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (186887561/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (119074421/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp262 rp263 h1 h2
  have hx9r : (62895004220078170679/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125819670972054987193/4096000000000000000) := imul_nn (62895004220078170679/2048000000000000000) (125819670972054987193/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5848649/1048576) (5856695/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11431/2048) (4023/1048576) (by norm_num) hx9
  have hc9r : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30650383/40000000) := cos_encl2 _ (11431/2048) (isub (7613010693/10000000000) (30650383/40000000) (imul_nn (3818887557/5000000000) (7637831329/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-24764421/10000000000) (24764421/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3212689211/5000000000) := sin_encl2 _ (11431/2048) (iadd (-6484033023/10000000000) (-3212689211/5000000000) (imul_py (-1613682369/2500000000) (-6454681969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-29303547/10000000000) (29303547/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7613010693/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (30650383/40000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6484033023/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3212689211/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1106024573/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (561412761/2500000000) := imul_nn (1106024573/5000000000) (561412761/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-118765853/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1866968723/10000000000) := imul_px (-118765853/625000000) (-1866968723/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (77098397/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (101461157/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-288175851/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-182874671/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp264 rp265 h1 h2
  have hx10r : (26364369056261810189/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65926465090084567347/2048000000000000000) := imul_nn (26364369056261810189/819200000000000000) (65926465090084567347/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (402201/524288) (406247/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1579/2048) (2023/524288) (by norm_num) hx10
  have hc10r : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7199057397/10000000000) := cos_encl2 _ (1579/2048) (isub (1786306791/2500000000) (7199057397/10000000000) (imul_nn (56032153/78125000) (7172168977/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1344421/500000000) (1344421/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1399234857/2000000000) := sin_encl2 _ (1579/2048) (iadd (1735193457/2500000000) (1399234857/2000000000) (imul_nn (3484224059/5000000000) (1393699999/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2767429/1000000000) (2767429/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1786306791/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7199057397/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1735193457/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1399234857/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (391332371/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1989216797/10000000000) := imul_nn (391332371/2000000000) (1989216797/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (950336993/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1933156889/10000000000) := imul_nn (950336993/5000000000) (1933156889/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (109105833/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3003828367/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (373985291/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (509391767/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp266 rp267 h1 h2
  have hx11r : (137278305420016697783/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137310677006304197169/4096000000000000000) := imul_nn (137278305420016697783/4096000000000000000) (137310677006304197169/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1100407/524288) (1104777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4307/2048) (2185/524288) (by norm_num) hx11
  have hc11r : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1007723047/2000000000) := cos_encl2 _ (4307/2048) (isub (-5110481069/10000000000) (-1007723047/2000000000) (imul_py (-5074570187/10000000000) (-5074526117/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-17955441/5000000000) (17955441/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2159479817/2500000000) := sin_encl2 _ (4307/2048) (iadd (2148886829/2500000000) (2159479817/2500000000) (imul_nn (2154173969/2500000000) (2154192677/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-264357/125000000) (264357/125000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5110481069/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1007723047/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2148886829/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2159479817/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-267779059/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-261551729/2000000000) := imul_px (-267779059/2000000000) (-261551729/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1115475263/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2263049077/10000000000) := imul_nn (1115475263/5000000000) (2263049077/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (138875053/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (848034861/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (744730277/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3281832611/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp268 rp269 h1 h2
  have hx12r : (284519326493968926437/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142293209486861379859/4096000000000000000) := imul_nn (284519326493968926437/8192000000000000000) (142293209486861379859/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1738035/524288) (1742541/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3399/1024) (2253/524288) (by norm_num) hx12
  have hc12r : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2458690813/2500000000) := cos_encl2 _ (3399/1024) (isub (-9850049993/10000000000) (-2458690813/2500000000) (imul_py (-4921226031/5000000000) (-9842361183/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-7597931/10000000000) (7597931/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13482631/78125000) := sin_encl2 _ (3399/1024) (iadd (-1810384177/10000000000) (-13482631/78125000) (imul_py (-442022159/2500000000) (-1768072309/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42295541/10000000000) (42295541/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9850049993/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2458690813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1810384177/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-13482631/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-491637219/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2430660017/10000000000) := imul_px (-491637219/2000000000) (-2430660017/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-112950219/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-213262713/5000000000) := imul_px (-112950219/2500000000) (-213262713/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-213887113/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-146918059/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (315890029/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (571061437/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp270 rp271 h1 h2
  have hx13r : (293684136479881124901/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14687669505637112909/409600000000000000) := imul_nn (293684136479881124901/8192000000000000000) (14687669505637112909/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4649579/1048576) (4658581/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4545/1024) (4501/1048576) (by norm_num) hx13
  have hc13r : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-16647819/62500000) := cos_encl2 _ (4545/1024) (isub (-1373162621/5000000000) (-16647819/62500000) (imul_py (-1352500301/5000000000) (-8453049/31250000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-258279/62500000) (258279/62500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9615499703/10000000000) := sin_encl2 _ (4545/1024) (iadd (-9638810763/10000000000) (-9615499703/10000000000) (imul_py (-481359979/500000000) (-4813555443/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11611183/10000000000) (11611183/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1373162621/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-16647819/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9638810763/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9615499703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-327703001/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-629338001/10000000000) := imul_px (-327703001/5000000000) (-629338001/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2300286333/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2271843899/10000000000) := imul_px (-2300286333/10000000000) (-2271843899/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1724841567/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-170491037/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (226833899/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (291731643/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp272 rp273 h1 h2
  have hx14r : (3777117814793875321/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18890042483226213997/512000000000000000) := imul_nn (3777117814793875321/102400000000000000) (18890042483226213997/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1433809/262144) (1436207/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11211/2048) (1199/262144) (by norm_num) hx14
  have hc14r : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6934857173/10000000000) := cos_encl2 _ (11211/2048) (isub (3434294409/5000000000) (6934857173/10000000000) (imul_nn (6901686899/10000000000) (1725439773/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-33098081/10000000000) (33098081/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1801193307/2500000000) := sin_encl2 _ (11211/2048) (iadd (-3633991879/5000000000) (-1801193307/2500000000) (imul_py (-361820817/500000000) (-3618170323/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-15783709/5000000000) (15783709/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3434294409/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (6934857173/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-3633991879/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1801193307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1556575691/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1984851/12500000) := imul_nn (1556575691/10000000000) (1984851/12500000) hp14 hc14 (by norm_num)
  have hi14 : (-1664157109/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-163276259/1000000000) := imul_px (-1664157109/10000000000) (-163276259/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-42066469/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (27994063/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-143732321/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-131162413/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp274 rp275 h1 h2
  have hx15r : (310069039975894428229/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (605746401038152517/16000000000000000) := imul_nn (310069039975894428229/8192000000000000000) (605746401038152517/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (9903/65536) (10513/65536) hx15r (by norm_num)
  have hd15 := dtrig _ (319/2048) (305/65536) (by norm_num) hx15
  have hc15r : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4943078133/5000000000) := cos_encl2 _ (319/2048) (isub (2467902437/2500000000) (4943078133/5000000000) (imul_nn (4939414757/5000000000) (19757873/20000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-3609883/5000000000) (3609883/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (15973023/100000000) := sin_encl2 _ (319/2048) (iadd (752666863/5000000000) (15973023/100000000) (imul_nn (387827403/2500000000) (775663207/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22987943/5000000000) (22987943/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2467902437/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4943078133/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (752666863/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (15973023/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1075985431/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1089031801/5000000000) := imul_nn (1075985431/5000000000) (1089031801/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (328156643/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (175954431/5000000000) := imul_nn (328156643/10000000000) (175954431/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (991852493/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1201008053/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1109166567/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-348695221/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp276 rp277 h1 h2
  have hx16r : (158729318053812585079/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39691687000416957447/1024000000000000000) := imul_nn (158729318053812585079/4096000000000000000) (39691687000416957447/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (138009/131072) (139239/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1083/1024) (615/131072) (by norm_num) hx16
  have hc16r : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950370339/10000000000) := cos_encl2 _ (1083/1024) (isub (4868562649/10000000000) (4950370339/10000000000) (imul_nn (306839967/625000000) (1227373379/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-40876823/10000000000) (40876823/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (873491689/1000000000) := sin_encl2 _ (1083/1024) (iadd (434437477/500000000) (873491689/1000000000) (imul_nn (1742357053/2000000000) (1742376233/2000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-921429/400000000) (921429/400000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4868562649/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4950370339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (434437477/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (873491689/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1023488581/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (131502533/1250000000) := imul_nn (1023488581/10000000000) (131502533/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (913291723/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (29004489/156250000) := imul_nn (913291723/5000000000) (29004489/156250000) hp16 hs16 (by norm_num)
  have hS16 : (3007193567/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (345403637/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (717416879/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (579448427/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp278 rp279 h1 h2
  have hx17r : (81100023670246261681/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162238295720742347193/4096000000000000000) := imul_nn (81100023670246261681/2048000000000000000) (162238295720742347193/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1992823/1048576) (2002825/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1951/1024) (5001/1048576) (by norm_num) hx17
  have hc17r : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6475331/20000000) := cos_encl2 _ (1951/1024) (isub (-3327803223/10000000000) (-6475331/20000000) (imul_py (-328275303/1000000000) (-3282715693/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-45050193/10000000000) (45050193/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9461477421/10000000000) := sin_encl2 _ (1951/1024) (iadd (2357514239/2500000000) (9461477421/10000000000) (imul_nn (9445713473/10000000000) (1180727613/1250000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-15656517/10000000000) (15656517/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3327803223/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-6475331/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2357514239/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9461477421/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-2136421/31250000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-657815609/10000000000) := imul_px (-2136421/31250000) (-657815609/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1915960331/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (485934959/2500000000) := imul_nn (1915960331/10000000000) (485934959/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2323538847/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2796220761/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (263337721/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (310263669/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp280 rp281 h1 h2
  have hx18r : (41368084488405656597/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8275567898622967339/204800000000000000) := imul_nn (41368084488405656597/1024000000000000000) (8275567898622967339/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (707595/262144) (710133/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2769/1024) (1269/262144) (by norm_num) hx18
  have hc18r : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9037559299/10000000000) := cos_encl2 _ (2769/1024) (isub (-2269670931/2500000000) (-9037559299/10000000000) (imul_py (-9058174579/10000000000) (-2264517111/2500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-4101829/2000000000) (4101829/2000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2140265573/5000000000) := sin_encl2 _ (2769/1024) (iadd (52409787/125000000) (2140265573/5000000000) (imul_nn (529579029/1250000000) (2118340937/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5481159/1250000000) (5481159/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2269670931/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9037559299/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (52409787/125000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2140265573/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-903245701/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-444528989/2500000000) := imul_px (-903245701/5000000000) (-444528989/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (824918989/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (10646839/125000000) := imul_nn (824918989/10000000000) (10646839/125000000) hp18 hs18 (by norm_num)
  have hS18 : (103409489/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (203620961/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3458296199/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (395438381/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp282 rp283 h1 h2
  have hx19r : (337135318675470470001/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21075926158007395171/512000000000000000) := imul_nn (337135318675470470001/8192000000000000000) (21075926158007395171/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (905733/262144) (908283/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3543/1024) (1275/262144) (by norm_num) hx19
  have hc19r : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-296316803/312500000) := cos_encl2 _ (3543/1024) (isub (-9512698719/10000000000) (-296316803/312500000) (imul_py (-1187184297/1250000000) (-9497362039/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-15224343/10000000000) (15224343/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3083942337/10000000000) := sin_encl2 _ (3543/1024) (iadd (-794091459/2500000000) (-3083942337/10000000000) (imul_py (-3130172599/10000000000) (-1565067787/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-46193237/10000000000) (46193237/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9512698719/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-296316803/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-794091459/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3083942337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1836539577/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-180970177/1000000000) := imul_px (-1836539577/10000000000) (-180970177/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-306617593/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-117716407/2000000000) := imul_px (-306617593/5000000000) (-117716407/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-329873033/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-158319393/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2845061013/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (134632071/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp284 rp285 h1 h2
  have hx20r : (343008349589550557451/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171544617180573494281/4096000000000000000) := imul_nn (343008349589550557451/8192000000000000000) (171544617180573494281/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4374249/1048576) (4385047/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (4277/1024) (5399/1048576) (by norm_num) hx20
  have hc20r : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529746887/5000000000) := cos_encl2 _ (4277/1024) (isub (-2574058403/5000000000) (-2529746887/5000000000) (imul_py (-2551919559/5000000000) (-2551885731/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-5534711/1250000000) (5534711/1250000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-428653677/500000000) := sin_encl2 _ (4277/1024) (iadd (-4312872861/5000000000) (-428653677/500000000) (imul_py (-8599466627/10000000000) (-1719870527/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-5255819/2000000000) (5255819/2000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-2574058403/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2529746887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4312872861/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-428653677/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-482915953/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-938161073/10000000000) := imul_px (-482915953/5000000000) (-938161073/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1618265619/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-397417421/2500000000) := imul_px (-1618265619/10000000000) (-397417421/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1142662019/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-864879019/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (613397697/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1776132091/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp286 rp287 h1 h2
  have hx21r : (348594774596786352019/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1089615552196298351/25600000000000000) := imul_nn (348594774596786352019/8192000000000000000) (1089615552196298351/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2544773/524288) (2550139/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (9951/2048) (2683/524288) (by norm_num) hx21
  have hc21r : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510368887/10000000000) := cos_encl2 _ (9951/2048) (isub (8806861/62500000) (1510368887/10000000000) (imul_nn (729861883/5000000000) (1459742881/10000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-25313003/5000000000) (25313003/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885284191/10000000000) := sin_encl2 _ (9951/2048) (iadd (-2475088489/2500000000) (-9885284191/10000000000) (imul_py (-9892883843/10000000000) (-77287143/78125000) pt57.2 hd21.1 (by norm_num)) (imul_px (-7470113/10000000000) (7470113/10000000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (8806861/62500000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1510368887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2475088489/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9885284191/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (127104953/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (275740097/10000000000) := imul_nn (127104953/5000000000) (275740097/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1807455501/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-891683047/5000000000) := imul_px (-1807455501/10000000000) (-891683047/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-507778533/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1454017941/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-580660107/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-7234003/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp288 rp289 h1 h2
  have hx22r : (353921269866965851127/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177002364006708614019/4096000000000000000) := imul_nn (353921269866965851127/8192000000000000000) (177002364006708614019/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2885767/524288) (2891129/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (11283/2048) (2681/524288) (by norm_num) hx22
  have hc22r : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1796897003/2500000000) := cos_encl2 _ (11283/2048) (isub (142320259/200000000) (1796897003/2500000000) (imul_nn (7151753727/10000000000) (1430369447/2000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-35740777/10000000000) (35740777/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6952691761/10000000000) := sin_encl2 _ (11283/2048) (iadd (-7025926543/10000000000) (-6952691761/10000000000) (imul_py (-1747338711/2500000000) (-349463173/500000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-36571699/10000000000) (36571699/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (142320259/200000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1796897003/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7025926543/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6952691761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1250614797/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (127854093/1000000000) := imul_nn (1250614797/10000000000) (127854093/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1249784301/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-61095583/500000000) := imul_px (-1249784301/10000000000) (-61095583/500000000) hp22 hs22 (by norm_num)
  have hS22 : (-156099867/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-175477011/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-228805551/1250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1229145663/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1455585/8388608) := rpow_mid 23 (by norm_num) rp290 rp291 h1 h2
  have hx23r : (179505476114781829397/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179547805286802281361/4096000000000000000) := imul_nn (179505476114781829397/4096000000000000000) (179547805286802281361/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6423013/1048576) (6434331/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (3139/512) (5659/1048576) (by norm_num) hx23
  have hc23r : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473099311/2500000000) := cos_encl2 _ (3139/512) (isub (395035009/400000000) (2473099311/2500000000) (imul_nn (4942032131/5000000000) (9884208207/10000000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-8189037/10000000000) (8189037/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-366002447/2500000000) := sin_encl2 _ (3139/512) (iadd (-1570718927/10000000000) (-366002447/2500000000) (imul_py (-1517375407/10000000000) (-379338327/2500000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-333397/62500000) (333397/62500000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (395035009/400000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (2473099311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1570718927/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-366002447/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (846395523/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (429130347/2500000000) := imul_nn (846395523/5000000000) (429130347/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-272549977/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-125470533/5000000000) := imul_px (-272549977/10000000000) (-125470533/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (912291711/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1541044377/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-420598877/2000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1480086729/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_py (-34011331/500000000) (-399127623/10000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-5880066771/2000000000) (-20687066697/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (19467097029/5000000000) (9869997981/2500000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (8853633583/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (4598449401/2500000000) := iadd (8853633583/10000000000) (4598449401/2500000000) (iadd (-1203222419/400000000) (-263577429/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (796939763/625000000) (5386036631/2500000000) hT hS23 (by norm_num)
  have f2 := imul_nx (647537943/10000000000) (464137433/5000000000) hM hI23 (by norm_num)
  have f3 := icmul (-6268649471/10000000000) (-2885822259/5000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (879720293/500000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (6791314513/2500000000) := isub (879720293/500000000) (6791314513/2500000000) (isub (5911380671/5000000000) (20896608581/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-757683269/10000000000) (-370298041/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-476288737/1250000000) (-350738539/1000000000) hT hi23 (by norm_num)
  have hY := iadd (-913598633/2000000000) (-132749421/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (5915004943/2500000000) (2999669319/1250000000) hT hr23 (by norm_num)
  have v2 := imul_nx (27446679/2500000000) (7519079/625000000) hM hi23 (by norm_num)
  have hYI := isub (5884928627/2500000000) (5971891959/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1956949711443/10000000000) (-977994604781/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16379213333/10000000000) (8737640381/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-167957301747/5000000000) (-331108102001/10000000000) hw hr23 (by norm_num)
  have g2 := imul_px (-476288737/10000000000) (-16440869/400000000) hwi hi23 (by norm_num)
  have hZ := iadd (-336390892231/10000000000) (-165759561863/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2772658567/10000000000) (2999669319/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (49083801733/10000000000) (10667331977/2000000000) hw hi23 (by norm_num)
  have hZI := isub (-25282000659/5000000000) (-23042066207/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4879408369/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (9738318971/5000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2733709519/5000000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (1903553663/1250000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4879408369/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2733709519/5000000000)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 23 σ t (143/256) (9/16) (57263/4096) (1455585/8388608) (4879408369/5000000000) (2733709519/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (57263/4096) ≤ t) (h4 : t ≤ (114553/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57263/4096) ≤ t ∧ t ≤ (114553/8192) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp181 rp182 h1 h2
  have hx2r : (19845843500175409341/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39701044487392608601/4096000000000000000) := imul_nn (19845843500175409341/2048000000000000000) (39701044487392608601/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (111639/32768) (111721/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (1745/512) (41/32768) (by norm_num) hx2
  have hc2r : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9643390463/10000000000) := cos_encl2 _ (1745/512) (isub (-2412497757/2500000000) (-9643390463/10000000000) (imul_py (-4823347261/5000000000) (-9646686969/10000000000) pt72.1 hd2.1 (by norm_num)) (imul_nx (-1648253/5000000000) (1648253/5000000000) pt72.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262255961/1000000000) := sin_encl2 _ (1745/512) (iadd (-1323350981/5000000000) (-262255961/1000000000) (imul_py (-1317315909/5000000000) (-1317314877/5000000000) pt72.2 hd2.1 (by norm_num)) (imul_nx (-47149/39062500) (47149/39062500) pt72.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2412497757/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9643390463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1323350981/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-262255961/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1642439739/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-654750997/1000000000) := imul_px (-1642439739/2500000000) (-654750997/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-112617941/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-356124441/2000000000) := imul_px (-112617941/625000000) (-356124441/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (857560261/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (345249003/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-112617941/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-356124441/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp184 rp185 h1 h2
  have hx3r : (31454917742974306907/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125849333503899842447/8192000000000000000) := imul_nn (31454917742974306907/2048000000000000000) (125849333503899842447/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2928121/1048576) (2932231/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5723/2048) (2055/1048576) (by norm_num) hx3
  have hc3r : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9396744883/10000000000) := cos_encl2 _ (5723/2048) (isub (-1882019703/2000000000) (-9396744883/10000000000) (imul_py (-9403430729/10000000000) (-9403412669/10000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-3333893/5000000000) (3333893/5000000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (855176527/2500000000) := sin_encl2 _ (5723/2048) (iadd (3383841871/10000000000) (855176527/2500000000) (imul_nn (1701135361/5000000000) (3402277257/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-18428851/10000000000) (18428851/10000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1882019703/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9396744883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3383841871/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (855176527/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5116124543/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5086983917/10000000000) := imul_px (-5116124543/10000000000) (-5086983917/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (183186299/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1859784831/10000000000) := imul_nn (183186299/1000000000) (1859784831/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1685883499/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1634493887/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (14987967/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (39581313/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp187 rp188 h1 h2
  have hx4r : (39691687000377445977/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7940208897473435567/409600000000000000) := imul_nn (39691687000377445977/2048000000000000000) (7940208897473435567/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (556461/1048576) (561747/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (273/512) (2643/1048576) (by norm_num) hx4
  have hc4r : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8624645479/10000000000) := cos_encl2 _ (273/512) (isub (13758391/16000000) (8624645479/10000000000) (imul_nn (1076475781/1250000000) (4305916803/5000000000) pt78.1 hd4.1 (by norm_num)) (imul_px (-12811873/10000000000) (12811873/10000000000) pt78.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2552325437/5000000000) := sin_encl2 _ (273/512) (iadd (2530610709/5000000000) (2552325437/5000000000) (imul_nn (635366009/1250000000) (254147211/500000000) pt78.2 hd4.1 (by norm_num)) (imul_px (-10853327/5000000000) (10853327/5000000000) pt78.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13758391/16000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8624645479/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2530610709/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2552325437/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (396406333/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1998739841/5000000000) := imul_nn (396406333/1000000000) (1998739841/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1166590031/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (473195987/2000000000) := imul_nn (1166590031/5000000000) (473195987/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2278179831/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (472597159/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (590788999/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2445142561/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp190 rp191 h1 h2
  have hx5r : (92161243179660441921/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18436594118316540947/819200000000000000) := imul_nn (92161243179660441921/4096000000000000000) (18436594118316540947/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3827915/1048576) (3833653/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3741/1024) (2869/1048576) (by norm_num) hx5
  have hc5r : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8705567169/10000000000) := cos_encl2 _ (3741/1024) (isub (-8732396231/10000000000) (-8705567169/10000000000) (imul_py (-8718998019/10000000000) (-8718965381/10000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-3349553/2500000000) (3349553/2500000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218242229/2500000000) := sin_encl2 _ (3741/1024) (iadd (-4920699203/10000000000) (-1218242229/2500000000) (imul_py (-195873729/400000000) (-2448412447/5000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-11927989/5000000000) (11927989/5000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8732396231/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8705567169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-4920699203/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1218242229/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-715243113/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-354288153/1000000000) := imul_px (-715243113/2000000000) (-354288153/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-251899373/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-991569603/5000000000) := imul_px (-251899373/1250000000) (-991569603/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-649017867/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-235979147/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (86990253/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (92400671/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp193 rp194 h1 h2
  have hx6r : (102601522486352629823/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41050284495716667317/1638400000000000000) := imul_nn (102601522486352629823/4096000000000000000) (41050284495716667317/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6500795/1048576) (6507077/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12703/2048) (3141/1048576) (by norm_num) hx6
  have hc6r : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9969987379/10000000000) := cos_encl2 _ (12703/2048) (isub (4982561111/5000000000) (9969987379/10000000000) (imul_nn (249188311/250000000) (9967577161/10000000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-1205109/5000000000) (1205109/5000000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774753759/10000000000) := sin_encl2 _ (12703/2048) (iadd (-417236473/5000000000) (-774753759/10000000000) (imul_py (-402307579/5000000000) (-804611547/10000000000) pt84.2 hd6.1 (by norm_num)) (imul_px (-7464447/2500000000) (7464447/2500000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4982561111/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9969987379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-417236473/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-774753759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (915697529/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1845159907/5000000000) := imul_nn (915697529/2500000000) (1845159907/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-154437109/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-284769253/10000000000) := imul_px (-154437109/5000000000) (-284769253/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1182377191/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2510424079/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (19543397/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (88617051/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp196 rp197 h1 h2
  have hx7r : (111428652865300904677/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55727461326208834203/2048000000000000000) := imul_nn (111428652865300904677/4096000000000000000) (55727461326208834203/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2172099/1048576) (2178877/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4249/2048) (3389/1048576) (by norm_num) hx7
  have hc7r : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4800210403/10000000000) := cos_encl2 _ (4249/2048) (isub (-2428420487/5000000000) (-4800210403/10000000000) (imul_py (-4828538299/10000000000) (-2414256539/5000000000) pt87.1 hd7.1 (by norm_num)) (imul_px (-1132107/400000000) (1132107/400000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8772615491/10000000000) := sin_encl2 _ (4249/2048) (iadd (4370679029/5000000000) (8772615491/10000000000) (imul_nn (1751392781/2000000000) (2189252411/2500000000) pt87.2 hd7.1 (by norm_num)) (imul_nx (-15605847/10000000000) (15605847/10000000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2428420487/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4800210403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4370679029/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8772615491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1650398277/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-323760281/2000000000) := imul_px (-1650398277/10000000000) (-323760281/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (589579269/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1490506851/5000000000) := imul_nn (589579269/2000000000) (1490506851/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (142871221/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (445811337/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2986983139/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (789561951/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp199 rp200 h1 h2
  have hx8r : (119075061001158907963/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238206266924152320031/8192000000000000000) := imul_nn (119075061001158907963/4096000000000000000) (238206266924152320031/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4129623/1048576) (4137129/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8073/2048) (3753/1048576) (by norm_num) hx8
  have hc8r : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3469586961/5000000000) := cos_encl2 _ (8073/2048) (isub (-6990583943/10000000000) (-3469586961/5000000000) (imul_py (-6964901239/10000000000) (-3482428313/5000000000) pt90.1 hd8.1 (by norm_num)) (imul_nx (-1605169/625000000) (1605169/625000000) pt90.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1787672367/2500000000) := sin_encl2 _ (8073/2048) (iadd (-360029607/500000000) (-1787672367/2500000000) (imul_py (-1435132757/2000000000) (-7175617823/10000000000) pt90.2 hd8.1 (by norm_num)) (imul_nx (-4985671/2000000000) (4985671/2000000000) pt90.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6990583943/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3469586961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-360029607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1787672367/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1102937609/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2171936783/10000000000) := imul_px (-1102937609/5000000000) (-2171936783/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1136071599/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2238140397/10000000000) := imul_px (-1136071599/5000000000) (-2238140397/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1491519113/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1280314109/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (714839941/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (920107407/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp202 rp203 h1 h2
  have hx9r : (31454917742987591923/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251698667007698076383/8192000000000000000) := imul_nn (31454917742987591923/1024000000000000000) (251698667007698076383/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2927917/524288) (2931923/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11445/2048) (2003/524288) (by norm_num) hx9
  have hc9r : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7706236383/10000000000) := cos_encl2 _ (11445/2048) (isub (1531452173/2000000000) (7706236383/10000000000) (imul_nn (7681720593/10000000000) (1536355331/2000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-1528733/625000000) (1528733/625000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3186486499/5000000000) := sin_encl2 _ (11445/2048) (iadd (-6431714939/10000000000) (-3186486499/5000000000) (imul_py (-6402367331/10000000000) (-3201160303/5000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-3668451/1250000000) (3668451/1250000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1531452173/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (7706236383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6431714939/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3186486499/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (561021321/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1138953937/5000000000) := imul_nn (561021321/2500000000) (1138953937/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1901168531/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1867703761/10000000000) := imul_px (-1901168531/10000000000) (-1867703761/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (752566171/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (199518753/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-118632859/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-473798177/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp205 rp206 h1 h2
  have hx10r : (13185293018006445793/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131884015078924566357/4096000000000000000) := imul_nn (13185293018006445793/409600000000000000) (131884015078924566357/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (811927/1048576) (820329/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (797/1024) (4201/1048576) (by norm_num) hx10
  have hc10r : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142981329/200000000) := cos_encl2 _ (797/1024) (isub (1418550577/2000000000) (142981329/200000000) (imul_nn (1780220273/2500000000) (7120938243/10000000000) pt96.1 hd10.1 (by norm_num)) (imul_px (-28128207/10000000000) (28128207/10000000000) pt96.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7049372377/10000000000) := sin_encl2 _ (797/1024) (iadd (6992257577/10000000000) (7049372377/10000000000) (imul_nn (7020786803/10000000000) (7020843151/10000000000) pt96.2 hd10.1 (by norm_num)) (imul_px (-14264613/5000000000) (14264613/5000000000) pt96.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1418550577/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (142981329/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6992257577/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7049372377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (979920507/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (996625709/5000000000) := imul_nn (979920507/5000000000) (996625709/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (966036277/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (245681929/1250000000) := imul_nn (966036277/5000000000) (245681929/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (542481437/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2990845183/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (186435991/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (508929539/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp208 rp209 h1 h2
  have hx11r : (68655338503099731571/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274686097184973974439/8192000000000000000) := imul_nn (68655338503099731571/2048000000000000000) (274686097184973974439/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2209543/1048576) (2218233/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1081/512) (4345/1048576) (by norm_num) hx11
  have hc11r : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5110346621/10000000000) := cos_encl2 _ (1081/512) (isub (-5181450137/10000000000) (-5110346621/10000000000) (imul_py (-5145920469/10000000000) (-5145876289/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-8882417/2500000000) (8882417/2500000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8595674663/10000000000) := sin_encl2 _ (1081/512) (iadd (8552954593/10000000000) (8595674663/10000000000) (imul_nn (8574277821/10000000000) (1714870287/2000000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-5330807/2500000000) (5330807/2500000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5181450137/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5110346621/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8552954593/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8595674663/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-685131641/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1338858547/10000000000) := imul_px (-685131641/5000000000) (-1338858547/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1120393313/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (227317393/1000000000) := imul_nn (1120393313/5000000000) (227317393/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1342143903/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (412996659/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (298653059/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (205689563/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp211 rp212 h1 h2
  have hx12r : (142293209486756588569/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284653511453267059829/8192000000000000000) := imul_nn (142293209486756588569/4096000000000000000) (284653511453267059829/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1742445/524288) (1746835/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6815/2048) (2195/524288) (by norm_num) hx12
  have hc12r : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227450797/1250000000) := cos_encl2 _ (6815/2048) (isub (-9835180751/10000000000) (-1227450797/1250000000) (imul_py (-2456859157/2500000000) (-9827350499/10000000000) pt102.1 hd12.1 (by norm_num)) (imul_nx (-7744123/10000000000) (7744123/10000000000) pt102.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-180856677/1000000000) := sin_encl2 _ (6815/2048) (iadd (-189087067/1000000000) (-180856677/1000000000) (imul_py (-924863413/5000000000) (-924855307/5000000000) pt102.2 hd12.1 (by norm_num)) (imul_nx (-10285961/2500000000) (10285961/2500000000) pt102.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9835180751/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1227450797/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-189087067/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-180856677/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1239208027/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1225292817/5000000000) := imul_px (-1239208027/5000000000) (-1225292817/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-476489893/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-225673391/5000000000) := imul_px (-476489893/10000000000) (-225673391/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1136272151/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-399299499/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2510040697/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1419843113/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (146876695056266280537/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29382264374539374379/819200000000000000) := imul_nn (146876695056266280537/4096000000000000000) (29382264374539374379/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4658249/1048576) (4667319/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9107/2048) (4535/1048576) (by norm_num) hx13
  have hc13r : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2583238023/10000000000) := cos_encl2 _ (9107/2048) (isub (-2666727527/10000000000) (-2583238023/10000000000) (imul_py (-2624995051/10000000000) (-2624970499/10000000000) pt105.1 hd13.1 (by norm_num)) (imul_nx (-10433119/2500000000) (10433119/2500000000) pt105.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9637878149/10000000000) := sin_encl2 _ (9107/2048) (iadd (-9660674147/10000000000) (-9637878149/10000000000) (imul_py (-9649321271/10000000000) (-385969241/400000000) pt105.2 hd13.1 (by norm_num)) (imul_nx (-2838219/2500000000) (2838219/2500000000) pt105.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2666727527/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2583238023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9660674147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9637878149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-321409329/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-308242367/5000000000) := imul_px (-321409329/5000000000) (-308242367/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2328719947/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2300060893/10000000000) := imul_px (-2328719947/10000000000) (-2300060893/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1779090809/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-353770933/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (725283/40000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (539625333/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp217 rp218 h1 h2
  have hx14r : (1889004248321310077/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37788991784939882507/1024000000000000000) := imul_nn (1889004248321310077/51200000000000000) (37788991784939882507/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1436137/262144) (1438487/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (11229/2048) (1175/262144) (by norm_num) hx14
  have hc14r : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3498627721/5000000000) := cos_encl2 _ (11229/2048) (isub (3466430313/5000000000) (3498627721/5000000000) (imul_nn (139300461/200000000) (3482546509/5000000000) pt108.1 hd14.1 (by norm_num)) (imul_nx (-4020303/1250000000) (4020303/1250000000) pt108.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-446511633/625000000) := sin_encl2 _ (11229/2048) (iadd (-225209283/312500000) (-446511633/625000000) (imul_py (-7175477633/10000000000) (-7175405551/10000000000) pt108.2 hd14.1 (by norm_num)) (imul_px (-31219423/10000000000) (31219423/10000000000) pt108.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3466430313/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3498627721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-225209283/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-446511633/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (793710791/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (404692509/2500000000) := imul_nn (793710791/5000000000) (404692509/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-833611503/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1635808919/10000000000) := imul_px (-833611503/5000000000) (-1635808919/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-191669227/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (6365197/312500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-92868891/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-548091793/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp220 rp221 h1 h2
  have hx15r : (155071078665662081273/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1211778416745952627/32000000000000000) := imul_nn (155071078665662081273/4096000000000000000) (1211778416745952627/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (167807/1048576) (177281/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (337/2048) (4737/1048576) (by norm_num) hx15
  have hc15r : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4936160291/5000000000) := cos_encl2 _ (337/2048) (isub (394296783/400000000) (4936160291/5000000000) (imul_nn (4932409873/5000000000) (9864920411/10000000000) pt111.1 hd15.1 (by norm_num)) (imul_px (-7400171/10000000000) (7400171/10000000000) pt111.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (420664323/2500000000) := sin_encl2 _ (337/2048) (iadd (1593509929/10000000000) (420664323/2500000000) (imul_nn (409518813/2500000000) (1638091969/10000000000) pt111.2 hd15.1 (by norm_num)) (imul_px (-44565323/10000000000) (44565323/10000000000) pt111.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (394296783/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4936160291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1593509929/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (420664323/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2171729553/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2198145649/10000000000) := imul_nn (2171729553/10000000000) (2198145649/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (43884109/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (374656169/10000000000) := imul_nn (43884109/1250000000) (374656169/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (990030163/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2401831953/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-141853673/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-721527417/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp223 rp224 h1 h2
  have hx16r : (79383374000781404723/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79402088974709039457/2048000000000000000) := imul_nn (79383374000781404723/2048000000000000000) (79402088974709039457/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1113899/1048576) (1123541/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2185/2048) (4821/1048576) (by norm_num) hx16
  have hc16r : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217180567/2500000000) := cos_encl2 _ (2185/2048) (isub (4788147263/10000000000) (1217180567/2500000000) (imul_nn (150887789/312500000) (4828460283/10000000000) pt114.1 hd16.1 (by norm_num)) (imul_px (-8052397/2000000000) (8052397/2000000000) pt114.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779252299/10000000000) := sin_encl2 _ (2185/2048) (iadd (4367380233/5000000000) (8779252299/10000000000) (imul_nn (1094620013/1250000000) (8757052661/10000000000) pt114.2 hd16.1 (by norm_num)) (imul_px (-11099819/5000000000) (11099819/5000000000) pt114.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4788147263/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1217180567/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4367380233/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8779252299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1017544251/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2042843/19531250) := imul_nn (1017544251/10000000000) (2042843/19531250) hp16 hc16 (by norm_num)
  have hi16 : (37125029/200000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1886025153/10000000000) := imul_nn (37125029/200000000) (1886025153/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2997604577/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3447767569/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (360711033/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (145562217/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp226 rp227 h1 h2
  have hx17r : (40559573930159317397/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324553088201774236383/8192000000000000000) := imul_nn (40559573930159317397/1024000000000000000) (324553088201774236383/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2002615/1048576) (2012489/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3921/2048) (4937/1048576) (by norm_num) hx17
  have hc17r : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-332587691/1000000000) := cos_encl2 _ (3921/2048) (isub (-3414570991/10000000000) (-332587691/1000000000) (imul_py (-3370242629/10000000000) (-421275659/1250000000) pt117.1 hd17.1 (by norm_num)) (imul_px (-22164181/5000000000) (22164181/5000000000) pt117.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (94308277/100000000) := sin_encl2 _ (3921/2048) (iadd (9398987181/10000000000) (94308277/100000000) (imul_nn (4707427631/5000000000) (9414959619/10000000000) pt117.2 hd17.1 (by norm_num)) (imul_nx (-15868081/10000000000) (15868081/10000000000) pt117.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3414570991/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-332587691/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9398987181/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (94308277/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-88660829/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-683257991/10000000000) := imul_px (-88660829/1250000000) (-683257991/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (482724803/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1959004523/10000000000) := imul_nn (482724803/2500000000) (1959004523/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (457663589/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1382254789/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1326160639/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3123502259/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp229 rp230 h1 h2
  have hx18r : (20688919746544276489/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16555037799119095709/409600000000000000) := imul_nn (20688919746544276489/512000000000000000) (16555037799119095709/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2840519/1048576) (2850873/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2779/1024) (5177/1048576) (by norm_num) hx18
  have hc18r : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9078525443/10000000000) := cos_encl2 _ (2779/1024) (isub (-1823919069/2000000000) (-9078525443/10000000000) (imul_py (-2274778961/2500000000) (-568687809/625000000) pt120.1 hd18.1 (by norm_num)) (imul_px (-20479501/10000000000) (20479501/10000000000) pt120.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (167717857/400000000) := sin_encl2 _ (2779/1024) (iadd (1025762017/2500000000) (167717857/400000000) (imul_nn (32406031/78125000) (165920901/400000000) pt120.2 hd18.1 (by norm_num)) (imul_nx (-449239/100000000) (449239/100000000) pt120.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1823919069/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9078525443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1025762017/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (167717857/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1835236093/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-4516143/25000000) := imul_px (-1835236093/10000000000) (-4516143/25000000) hp18 hc18 (by norm_num)
  have hi18 : (816430021/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (843792551/10000000000) := imul_nn (816430021/10000000000) (843792551/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (113270463/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (479026189/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3468751299/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (396729481/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp232 rp233 h1 h2
  have hx19r : (168607409263953969237/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42161789797569480101/1024000000000000000) := imul_nn (168607409263953969237/4096000000000000000) (42161789797569480101/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (908277/262144) (910859/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3553/1024) (1291/262144) (by norm_num) hx19
  have hc19r : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4725233841/5000000000) := cos_encl2 _ (3553/1024) (isub (-2370581329/2500000000) (-4725233841/5000000000) (imul_py (-4733226949/5000000000) (-94663391/100000000) pt123.1 hd19.1 (by norm_num)) (imul_nx (-7935709/5000000000) (7935709/5000000000) pt123.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317611141/1000000000) := sin_encl2 _ (3553/1024) (iadd (-3269390789/10000000000) (-317611141/1000000000) (imul_py (-3222770641/10000000000) (-1611365779/5000000000) pt123.2 hd19.1 (by norm_num)) (imul_nx (-11655037/2500000000) (11655037/2500000000) pt123.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2370581329/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4725233841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-3269390789/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-317611141/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-462963331/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-912261159/5000000000) := imul_px (-462963331/2500000000) (-912261159/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-638496571/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-613185119/10000000000) := imul_px (-638496571/10000000000) (-613185119/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-87423217/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-43323497/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (353781841/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3354109691/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp235 rp236 h1 h2
  have hx20r : (171544617180468244887/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343170119132532970511/8192000000000000000) := imul_nn (171544617180468244887/4096000000000000000) (343170119132532970511/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4385033/1048576) (4395767/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8575/2048) (5367/1048576) (by norm_num) hx20
  have hc20r : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-310690483/625000000) := cos_encl2 _ (8575/2048) (isub (-5059675027/10000000000) (-310690483/625000000) (imul_py (-2507697113/5000000000) (-5015328529/10000000000) pt126.1 hd20.1 (by norm_num)) (imul_nx (-44280801/10000000000) (44280801/10000000000) pt126.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8625563949/10000000000) := sin_encl2 _ (8575/2048) (iadd (-8677018561/10000000000) (-8625563949/10000000000) (imul_py (-8651347917/10000000000) (-8651234593/10000000000) pt126.2 hd20.1 (by norm_num)) (imul_nx (-6417661/2500000000) (6417661/2500000000) pt126.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-5059675027/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-310690483/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8677018561/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8625563949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-480206347/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-93261071/1000000000) := imul_px (-480206347/5000000000) (-93261071/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-205880781/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-323645789/2000000000) := imul_px (-205880781/1250000000) (-323645789/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1179592083/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-35981613/200000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (7395053/62500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (867940373/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp238 rp239 h1 h2
  have hx21r : (174338488351302429503/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2179744867553962681/51200000000000000) := imul_nn (174338488351302429503/4096000000000000000) (2179744867553962681/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (637533/131072) (638883/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2493/512) (675/131072) (by norm_num) hx21
  have hc21r : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1611972089/10000000000) := cos_encl2 _ (2493/512) (isub (1510217343/10000000000) (1611972089/10000000000) (imul_nn (312216873/2000000000) (1561105067/10000000000) pt129.1 hd21.1 (by norm_num)) (imul_nx (-25433511/5000000000) (25433511/5000000000) pt129.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934612769/5000000000) := sin_encl2 _ (2493/512) (iadd (-4942717703/5000000000) (-4934612769/5000000000) (imul_py (-4938697981/5000000000) (-4938632491/5000000000) pt129.2 hd21.1 (by norm_num)) (imul_px (-2009861/2500000000) (2009861/2500000000) pt129.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1510217343/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (1611972089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4942717703/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4934612769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (275711979/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (297810051/10000000000) := imul_nn (275711979/10000000000) (297810051/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1826323199/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1801769607/10000000000) := imul_px (-1826323199/10000000000) (-1801769607/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2083472187/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1501270599/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-643114719/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-65888861/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp241 rp242 h1 h2
  have hx22r : (177002364006603250099/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354088186159657926789/8192000000000000000) := imul_nn (177002364006603250099/4096000000000000000) (354088186159657926789/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (722777/131072) (724135/131072) hx22r (by norm_num)
  have hd22 := dtrig _ (1413/256) (679/131072) (by norm_num) hx22
  have hc22r : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3629481881/5000000000) := cos_encl2 _ (1413/256) (isub (449200981/625000000) (3629481881/5000000000) (imul_nn (1805760317/2500000000) (722313819/1000000000) pt132.1 hd22.1 (by norm_num)) (imul_nx (-8956393/2500000000) (8956393/2500000000) pt132.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6878143077/10000000000) := sin_encl2 _ (1413/256) (iadd (-6953072771/10000000000) (-6878143077/10000000000) (imul_py (-3457827161/5000000000) (-3457780763/5000000000) pt132.2 hd22.1 (by norm_num)) (imul_px (-37418449/10000000000) (37418449/10000000000) pt132.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (449200981/625000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (3629481881/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6953072771/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6878143077/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1278472559/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1306922887/10000000000) := imul_nn (1278472559/10000000000) (1306922887/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-125184947/1000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-244698853/2000000000) := imul_px (-125184947/1000000000) (-244698853/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-201249907/2500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-3036683/156250000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1894964189/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-644691563/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp244 rp245 h1 h2
  have hx23r : (89773902643348430089/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359180268917434673991/8192000000000000000) := imul_nn (89773902643348430089/2048000000000000000) (359180268917434673991/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6433849/1048576) (6444999/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12577/2048) (5575/1048576) (by norm_num) hx23
  have hc23r : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4953387773/5000000000) := cos_encl2 _ (12577/2048) (isub (618223701/625000000) (4953387773/5000000000) (imul_nn (9899107423/10000000000) (9899247339/10000000000) pt135.1 hd23.1 (by norm_num)) (imul_nx (-7528207/10000000000) (7528207/10000000000) pt135.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-681646993/5000000000) := sin_encl2 _ (12577/2048) (iadd (-734288669/5000000000) (-681646993/5000000000) (imul_py (-1415945669/10000000000) (-283185131/2000000000) pt135.2 hd23.1 (by norm_num)) (imul_px (-52631669/10000000000) (52631669/10000000000) pt135.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (618223701/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4953387773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-734288669/5000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-681646993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (343275299/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (870100357/5000000000) := imul_nn (343275299/2000000000) (870100357/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-51593363/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-59139337/2500000000) := imul_px (-51593363/2000000000) (-59139337/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (911376867/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (772926501/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-538232751/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-762970237/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp246 rp247 h1 h2
  have hx24r : (181984896487160318263/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364055600427951012179/8192000000000000000) := imul_nn (181984896487160318263/4096000000000000000) (364055600427951012179/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (234451/524288) (240173/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (927/2048) (2861/524288) (by norm_num) hx24
  have hc24r : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9016836137/10000000000) := cos_encl2 _ (927/2048) (isub (8968971803/10000000000) (9016836137/10000000000) (imul_nn (8992837021/10000000000) (8992970919/10000000000) pt138.1 hd24.1 (by norm_num)) (imul_px (-11932609/5000000000) (11932609/5000000000) pt138.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (884491283/2000000000) := sin_encl2 _ (927/2048) (iadd (1081060843/2500000000) (884491283/2000000000) (imul_nn (874663467/2000000000) (1093345613/2500000000) pt138.2 hd24.1 (by norm_num)) (imul_px (-49073963/10000000000) (49073963/10000000000) pt138.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (8968971803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9016836137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1081060843/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (884491283/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1519724779/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1546922939/10000000000) := imul_nn (1519724779/10000000000) (1546922939/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (366355249/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (37935697/500000000) := imul_nn (366355249/5000000000) (37935697/500000000) hp24 hs24 (by norm_num)
  have hS24 : (1215550823/5000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3092775941/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-710110253/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-383613267/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2813847/16777216) := rpow_mid 25 (by norm_num) rp292 rp293 h1 h2
  have hx25r : (23040310794921710041/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368731882366229897747/8192000000000000000) := imul_nn (23040310794921710041/512000000000000000) (368731882366229897747/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (533697/524288) (539455/524288) hx25r (by norm_num)
  have hd25 := dtrig _ (131/128) (2879/524288) (by norm_num) hx25
  have hc25r : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (525122739/1000000000) := cos_encl2 _ (131/128) (isub (1031473803/2000000000) (525122739/1000000000) (imul_nn (5204258969/10000000000) (1301084359/2500000000) pt141.1 hd25.1 (by norm_num)) (imul_px (-23444977/5000000000) (23444977/5000000000) pt141.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4283799449/5000000000) := sin_encl2 _ (131/128) (iadd (1063789181/1250000000) (4283799449/5000000000) (imul_nn (8538891801/10000000000) (1707804109/2000000000) pt141.2 hd25.1 (by norm_num)) (imul_px (-28578353/10000000000) (28578353/10000000000) pt141.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1031473803/2000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (525122739/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1063789181/1250000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (4283799449/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (854175901/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (440363599/5000000000) := imul_nn (854175901/10000000000) (440363599/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1409498649/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1436943559/10000000000) := imul_nn (1409498649/10000000000) (1436943559/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3285277547/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3973503139/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-10721857/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (26788681/400000000) := SI_step 24 hI24 hi25 (by norm_num)
  have e1 := imul_py (-1769450617/10000000000) (-725071021/5000000000) hM hS25 (by norm_num)
  have e2 := imul_px (-37482327/2500000000) (4682500877/5000000000) hT hI25 (by norm_num)
  have e3 := icmul (854175901/400000000) (440363599/200000000) (((25:ℕ)):ℝ) (by positivity) hr25 (by norm_num)
  have hPR : (6073443/3125000) ≤ PRe 25 σ t ∧ PRe 25 σ t ≤ (14966519831/5000000000) := iadd (6073443/3125000) (14966519831/5000000000) (iadd (-76775197/400000000) (123669683/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (45928918011/10000000000) (55563562633/10000000000) hT hS25 (by norm_num)
  have f2 := imul_nx (-298233363/10000000000) (4774577/10000000000) hM hI25 (by norm_num)
  have f3 := icmul (1409498649/400000000) (1436943559/400000000) (((25:ℕ)):ℝ) (by positivity) hi25 (by norm_num)
  have hPI : (10000554459/10000000000) ≤ PIm 25 σ t ∧ PIm 25 σ t ≤ (20624329771/10000000000) := isub (10000554459/10000000000) (20624329771/10000000000) (isub (22962071717/5000000000) (13965448999/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-392198831/10000000000) (-377038581/10000000000) hM hr25 (by norm_num)
  have u2 := imul_nn (19705107699/10000000000) (10046764863/5000000000) hT hi25 (by norm_num)
  have hY := iadd (4828227217/2500000000) (3943298229/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11941570951/10000000000) (3078916709/2500000000) hT hr25 (by norm_num)
  have v2 := imul_py (-639888929/10000000000) (-622161513/10000000000) hM hi25 (by norm_num)
  have hYI := isub (785233279/625000000) (2591111153/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-978937972859/5000000000) (-1956915226577/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7645435333/5000000000) (1024183631/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-172435459571/10000000000) (-41788745671/2500000000) hw hr25 (by norm_num)
  have g2 := imul_nn (1077623077/5000000000) (470942103/2000000000) hwi hi25 (by norm_num)
  have hZ := iadd (-170280213417/10000000000) (-164800272169/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (653054661/5000000000) (45101319/312500000) hwi hr25 (by norm_num)
  have g4 := imul_py (-281335722953/10000000000) (-137913468403/5000000000) hw hi25 (by norm_num)
  have hZI := isub (17320815383/625000000) (282778965161/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1801834263/2000000000) ≤ PRe2 25 σ t ∧ PRe2 25 σ t ≤ (4931812747/2500000000) := PRe2_encl 25 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1111638349/2500000000) ≤ PIm2 25 σ t ∧ PIm2 25 σ t ≤ (1528506009/1000000000) := PIm2_encl 25 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1801834263/2000000000)^2 ≤ PRe2 25 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1111638349/2500000000)^2 ≤ PIm2 25 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 25 σ t (71/128) (143/256) (114553/8192) (2813847/16777216) (1801834263/2000000000) (1111638349/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp25.2 hdR hdI (by norm_num)

end RB2_H_c68
end EM

#print axioms EM.RB2_H_c68.tile0
#print axioms EM.RB2_H_c68.tile1
#print axioms EM.RB2_H_c68.tile2
#print axioms EM.RB2_H_c68.tile3
#print axioms EM.RB2_H_c68.tile4
#print axioms EM.RB2_H_c68.tile5
#print axioms EM.RB2_H_c68.tile6
#print axioms EM.RB2_H_c68.tile7
#print axioms EM.RB2_H_c68.tile8
#print axioms EM.RB2_H_c68.tile9
