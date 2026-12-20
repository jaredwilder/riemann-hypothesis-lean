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
namespace RB2_H_c7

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

theorem pt0 : ((-2460620891/2500000000) ≤ Real.cos (3035/1024) ∧ Real.cos (3035/1024) ≤ (-9842483563/10000000000)) ∧ ((110494579/625000000) ≤ Real.sin (3035/1024) ∧ Real.sin (3035/1024) ≤ (353582653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2480266241/5000000000) ≤ Real.cos (535/256) ∧ Real.cos (535/256) ≤ (-4960532481/10000000000)) ∧ ((8682921023/10000000000) ≤ Real.sin (535/256) ∧ Real.sin (535/256) ≤ (135670641/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4687448269/5000000000) ≤ Real.cos (3035/512) ∧ Real.cos (3035/512) ≤ (9374896539/10000000000)) ∧ ((-3480131449/10000000000) ≤ Real.sin (3035/512) ∧ Real.sin (3035/512) ≤ (-435016431/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 11 16 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 10 16 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1084767377/1250000000) ≤ Real.cos (5369/2048) ∧ Real.cos (5369/2048) ≤ (-1735627803/2000000000)) ∧ ((124222339/250000000) ≤ Real.sin (5369/2048) ∧ Real.sin (5369/2048) ≤ (4968893561/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 11 16 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 10 16 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1675965777/5000000000) ≤ Real.cos (10351/2048) ∧ Real.cos (10351/2048) ≤ (670386311/2000000000)) ∧ ((-9421494301/10000000000) ≤ Real.sin (10351/2048) ∧ Real.sin (10351/2048) ≤ (-94214943/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 11 16 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 10 16 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((1692443177/2500000000) ≤ Real.cos (847/1024) ∧ Real.cos (847/1024) ≤ (6769772709/10000000000)) ∧ ((736003923/1000000000) ≤ Real.sin (847/1024) ∧ Real.sin (847/1024) ≤ (7360039231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 11 16 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 10 16 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2153589933/2500000000) ≤ Real.cos (5343/2048) ∧ Real.cos (5343/2048) ≤ (-8614359731/10000000000)) ∧ ((317416367/625000000) ≤ Real.sin (5343/2048) ∧ Real.sin (5343/2048) ≤ (5078661873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 11 16 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 10 16 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-2537208327/5000000000) ≤ Real.cos (8561/2048) ∧ Real.cos (8561/2048) ≤ (-5074416653/10000000000)) ∧ ((-2154215281/2500000000) ≤ Real.sin (8561/2048) ∧ Real.sin (8561/2048) ≤ (-8616861123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 11 16 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 10 16 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-4885577977/5000000000) ≤ Real.cos (5995/2048) ∧ Real.cos (5995/2048) ≤ (-9771155953/10000000000)) ∧ ((2127089871/10000000000) ≤ Real.sin (5995/2048) ∧ Real.sin (5995/2048) ≤ (132943117/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1113073047/2500000000) ≤ Real.cos (2081/1024) ∧ Real.cos (2081/1024) ≤ (-4452292187/10000000000)) ∧ ((2238541577/2500000000) ≤ Real.sin (2081/1024) ∧ Real.sin (2081/1024) ≤ (8954166309/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 12 16 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 11 16 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((181942527/200000000) ≤ Real.cos (11991/2048) ∧ Real.cos (11991/2048) ≤ (9097126351/10000000000)) ∧ ((-4152383913/10000000000) ≤ Real.sin (11991/2048) ∧ Real.sin (11991/2048) ≤ (-519047989/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 12 16 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 11 16 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-822518273/1000000000) ≤ Real.cos (5195/2048) ∧ Real.cos (5195/2048) ≤ (-8225182729/10000000000)) ∧ ((5687386839/10000000000) ≤ Real.sin (5195/2048) ∧ Real.sin (5195/2048) ≤ (142184671/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 12 16 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 11 16 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((489154497/2000000000) ≤ Real.cos (10157/2048) ∧ Real.cos (10157/2048) ≤ (1222886243/5000000000)) ∧ ((-4848149053/5000000000) ≤ Real.sin (10157/2048) ∧ Real.sin (10157/2048) ≤ (-1939259621/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 12 16 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 11 16 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((7487584021/10000000000) ≤ Real.cos (371/512) ∧ Real.cos (371/512) ≤ (3743792011/5000000000)) ∧ ((3314215047/5000000000) ≤ Real.sin (371/512) ∧ Real.sin (371/512) ≤ (1325686019/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 12 16 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 11 16 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-988713963/1000000000) ≤ Real.cos (3063/1024) ∧ Real.cos (3063/1024) ≤ (-9887139629/10000000000)) ∧ ((749077757/5000000000) ≤ Real.sin (3063/1024) ∧ Real.sin (3063/1024) ≤ (299631103/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-5333064417/10000000000) ≤ Real.cos (4369/2048) ∧ Real.cos (4369/2048) ≤ (-166658263/312500000)) ∧ ((2114805309/2500000000) ≤ Real.sin (4369/2048) ∧ Real.sin (4369/2048) ≤ (8459221237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((9552551403/10000000000) ≤ Real.cos (12253/2048) ∧ Real.cos (12253/2048) ≤ (2388137851/2500000000)) ∧ ((-739457643/2500000000) ≤ Real.sin (12253/2048) ∧ Real.sin (12253/2048) ≤ (-2957830571/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-280562799/312500000) ≤ Real.cos (1375/512) ∧ Real.cos (1375/512) ≤ (-8978009567/10000000000)) ∧ ((2202007277/5000000000) ≤ Real.sin (1375/512) ∧ Real.sin (1375/512) ≤ (880802911/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((4010025869/10000000000) ≤ Real.cos (41/8) ∧ Real.cos (41/8) ≤ (401002587/1000000000)) ∧ ((-9160769211/10000000000) ≤ Real.sin (41/8) ∧ Real.sin (41/8) ≤ (-916076921/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((6182383823/10000000000) ≤ Real.cos (463/512) ∧ Real.cos (463/512) ≤ (386398989/625000000)) ∧ ((982488313/1250000000) ≤ Real.sin (463/512) ∧ Real.sin (463/512) ≤ (1571981301/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-1125191791/1250000000) ≤ Real.cos (5511/2048) ∧ Real.cos (5511/2048) ≤ (-9001534327/10000000000)) ∧ ((435572953/1000000000) ≤ Real.sin (5511/2048) ∧ Real.sin (5511/2048) ≤ (4355729531/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-86145573/200000000) ≤ Real.cos (8739/2048) ∧ Real.cos (8739/2048) ≤ (-4307278649/10000000000)) ∧ ((-9024818593/10000000000) ≤ Real.sin (8739/2048) ∧ Real.sin (8739/2048) ≤ (-282025581/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9913233937/10000000000) ≤ Real.cos (1541/512) ∧ Real.cos (1541/512) ≤ (-619577121/625000000)) ∧ ((1314455371/10000000000) ≤ Real.sin (1541/512) ∧ Real.sin (1541/512) ≤ (328613843/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-2789284587/5000000000) ≤ Real.cos (4429/2048) ∧ Real.cos (4429/2048) ≤ (-5578569173/10000000000)) ∧ ((414968571/500000000) ≤ Real.sin (4429/2048) ∧ Real.sin (4429/2048) ≤ (8299371421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((1930888283/2000000000) ≤ Real.cos (1541/256) ∧ Real.cos (1541/256) ≤ (1206805177/1250000000)) ∧ ((-32576259/125000000) ≤ Real.sin (1541/256) ∧ Real.sin (1541/256) ≤ (-2606100719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-2288743733/2500000000) ≤ Real.cos (2793/1024) ∧ Real.cos (2793/1024) ≤ (-9154974931/10000000000)) ∧ ((4023236757/10000000000) ≤ Real.sin (2793/1024) ∧ Real.sin (2793/1024) ≤ (2011618379/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((4434874949/10000000000) ≤ Real.cos (331/64) ∧ Real.cos (331/64) ≤ (88697499/200000000)) ∧ ((-4481402799/5000000000) ≤ Real.sin (331/64) ∧ Real.sin (331/64) ≤ (-8962805597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((5771463/10000000) ≤ Real.cos (1957/2048) ∧ Real.cos (1957/2048) ≤ (5771463001/10000000000)) ∧ ((4083203853/5000000000) ≤ Real.sin (1957/2048) ∧ Real.sin (1957/2048) ≤ (8166407707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-9226162379/10000000000) ≤ Real.cos (5623/2048) ∧ Real.cos (5623/2048) ≤ (-4613081189/5000000000)) ∧ ((3857191693/10000000000) ≤ Real.sin (5623/2048) ∧ Real.sin (5623/2048) ≤ (1928595847/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-1890217047/5000000000) ≤ Real.cos (8857/2048) ∧ Real.cos (8857/2048) ≤ (-3780434093/10000000000)) ∧ ((-9257878703/10000000000) ≤ Real.sin (8857/2048) ∧ Real.sin (8857/2048) ≤ (-4628939351/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((85467043/100000000) ≤ Real.cos (5875/1024) ∧ Real.cos (5875/1024) ≤ (8546704301/10000000000)) ∧ ((-2595854657/5000000000) ≤ Real.sin (5875/1024) ∧ Real.sin (5875/1024) ≤ (-5191709313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-9900612849/10000000000) ≤ Real.cos (6145/2048) ∧ Real.cos (6145/2048) ≤ (-618788303/625000000)) ∧ ((351591491/2500000000) ≤ Real.sin (6145/2048) ∧ Real.sin (6145/2048) ≤ (281273193/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-2728201097/5000000000) ≤ Real.cos (4399/2048) ∧ Real.cos (4399/2048) ≤ (-5456402193/10000000000)) ∧ ((8380195409/10000000000) ≤ Real.sin (4399/2048) ∧ Real.sin (4399/2048) ≤ (838019541/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((4802213477/5000000000) ≤ Real.cos (6145/1024) ∧ Real.cos (6145/1024) ≤ (1920885391/2000000000)) ∧ ((-2784776989/10000000000) ≤ Real.sin (6145/1024) ∧ Real.sin (6145/1024) ≤ (-696194247/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-1813698207/2000000000) ≤ Real.cos (5543/2048) ∧ Real.cos (5543/2048) ≤ (-4534245517/5000000000)) ∧ ((842910917/2000000000) ≤ Real.sin (5543/2048) ∧ Real.sin (5543/2048) ≤ (2107277293/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((844722081/2000000000) ≤ Real.cos (659/128) ∧ Real.cos (659/128) ≤ (2111805203/5000000000)) ∧ ((-9064276869/10000000000) ≤ Real.sin (659/128) ∧ Real.sin (659/128) ≤ (-2266069217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((5980844593/10000000000) ≤ Real.cos (119/128) ∧ Real.cos (119/128) ≤ (2990422297/5000000000)) ∧ ((4007165393/5000000000) ≤ Real.sin (119/128) ∧ Real.sin (119/128) ≤ (8014330787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-455862827/500000000) ≤ Real.cos (5567/2048) ∧ Real.cos (5567/2048) ≤ (-9117256539/10000000000)) ∧ ((4107996251/10000000000) ≤ Real.sin (5567/2048) ∧ Real.sin (5567/2048) ≤ (1026999063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-2022767511/5000000000) ≤ Real.cos (4399/1024) ∧ Real.cos (4399/1024) ≤ (-4045535021/10000000000)) ∧ ((-9145143323/10000000000) ≤ Real.sin (4399/1024) ∧ Real.sin (4399/1024) ≤ (-4572571661/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((1048205159/1250000000) ≤ Real.cos (1461/256) ∧ Real.cos (1461/256) ≤ (8385641273/10000000000)) ∧ ((-5448029043/10000000000) ≤ Real.sin (1461/256) ∧ Real.sin (1461/256) ≤ (-2724014521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((7647163489/10000000000) ≤ Real.cos (717/1024) ∧ Real.cos (717/1024) ≤ (764716349/1000000000)) ∧ ((6443670581/10000000000) ≤ Real.sin (717/1024) ∧ Real.sin (717/1024) ≤ (3221835291/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-726673403/2500000000) ≤ Real.cos (3821/2048) ∧ Real.cos (3821/2048) ≤ (-2906693611/10000000000)) ∧ ((4784117793/5000000000) ≤ Real.sin (3821/2048) ∧ Real.sin (3821/2048) ≤ (9568235587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-9935362359/10000000000) ≤ Real.cos (6201/2048) ∧ Real.cos (6201/2048) ≤ (-4967681179/5000000000)) ∧ ((283788523/2500000000) ≤ Real.sin (6201/2048) ∧ Real.sin (6201/2048) ≤ (1135154093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-2907657279/5000000000) ≤ Real.cos (561/256) ∧ Real.cos (561/256) ≤ (-5815314557/10000000000)) ∧ ((508452449/625000000) ≤ Real.sin (561/256) ∧ Real.sin (561/256) ≤ (1627047837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((9742285037/10000000000) ≤ Real.cos (6201/1024) ∧ Real.cos (6201/1024) ≤ (4871142519/5000000000)) ∧ ((-2255633449/10000000000) ≤ Real.sin (6201/1024) ∧ Real.sin (6201/1024) ≤ (-281954181/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-931757327/1000000000) ≤ Real.cos (5673/2048) ∧ Real.cos (5673/2048) ≤ (-9317573269/10000000000)) ∧ ((453852061/1250000000) ≤ Real.sin (5673/2048) ∧ Real.sin (5673/2048) ≤ (3630816489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((485425073/1000000000) ≤ Real.cos (10689/2048) ∧ Real.cos (10689/2048) ≤ (4854250731/10000000000)) ∧ ((-874278273/1000000000) ≤ Real.sin (10689/2048) ∧ Real.sin (10689/2048) ≤ (-8742782729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((2672687417/5000000000) ≤ Real.cos (1031/1024) ∧ Real.cos (1031/1024) ≤ (1069074967/2000000000)) ∧ ((8451447679/10000000000) ≤ Real.sin (1031/1024) ∧ Real.sin (1031/1024) ≤ (13205387/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-4712418813/5000000000) ≤ Real.cos (717/256) ∧ Real.cos (717/256) ≤ (-75398701/80000000)) ∧ ((3342519367/10000000000) ≤ Real.sin (717/256) ∧ Real.sin (717/256) ≤ (417814921/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-3236423319/10000000000) ≤ Real.cos (561/128) ∧ Real.cos (561/128) ≤ (-1618211659/5000000000)) ∧ ((-9461794973/10000000000) ≤ Real.sin (561/128) ∧ Real.sin (561/128) ≤ (-2365448743/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((8847469847/10000000000) ≤ Real.cos (11875/2048) ∧ Real.cos (11875/2048) ≤ (1105933731/1250000000)) ∧ ((-4660716393/10000000000) ≤ Real.sin (11875/2048) ∧ Real.sin (11875/2048) ≤ (-582589549/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-9954713373/10000000000) ≤ Real.cos (6239/2048) ∧ Real.cos (6239/2048) ≤ (-2488678343/2500000000)) ∧ ((29706929/312500000) ≤ Real.sin (6239/2048) ∧ Real.sin (6239/2048) ≤ (950621729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-6047233943/10000000000) ≤ Real.cos (4547/2048) ∧ Real.cos (4547/2048) ≤ (-3023616971/5000000000)) ∧ ((1592871139/2000000000) ≤ Real.sin (4547/2048) ∧ Real.sin (4547/2048) ≤ (497772231/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((9818338357/10000000000) ≤ Real.cos (12477/2048) ∧ Real.cos (12477/2048) ≤ (4909169179/5000000000)) ∧ ((-237178463/1250000000) ≤ Real.sin (12477/2048) ∧ Real.sin (12477/2048) ≤ (-1897427703/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-4731679867/5000000000) ≤ Real.cos (45/16) ∧ Real.cos (45/16) ≤ (-9463359733/10000000000)) ∧ ((3231845069/10000000000) ≤ Real.sin (45/16) ∧ Real.sin (45/16) ≤ (323184507/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((5262739101/10000000000) ≤ Real.cos (5393/1024) ∧ Real.cos (5393/1024) ≤ (2631369551/5000000000)) ∧ ((-4251575507/5000000000) ≤ Real.sin (5393/1024) ∧ Real.sin (5393/1024) ≤ (-8503151013/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((2452619541/5000000000) ≤ Real.cos (2167/2048) ∧ Real.cos (2167/2048) ≤ (4905239083/10000000000)) ∧ ((8714277339/10000000000) ≤ Real.sin (2167/2048) ∧ Real.sin (2167/2048) ≤ (435713867/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-299795329/312500000) ≤ Real.cos (731/256) ∧ Real.cos (731/256) ≤ (-9593450527/10000000000)) ∧ ((1411179203/5000000000) ≤ Real.sin (731/256) ∧ Real.sin (731/256) ≤ (2822358407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-1340744329/5000000000) ≤ Real.cos (9095/2048) ∧ Real.cos (9095/2048) ≤ (-2681488657/10000000000)) ∧ ((-1204221861/1250000000) ≤ Real.sin (9095/2048) ∧ Real.sin (9095/2048) ≤ (-9633774887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((9113277153/10000000000) ≤ Real.cos (11999/2048) ∧ Real.cos (11999/2048) ≤ (4556638577/5000000000)) ∧ ((-4116816673/10000000000) ≤ Real.sin (11999/2048) ∧ Real.sin (11999/2048) ≤ (-128650521/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (6817/512) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6817/512) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2362592164935399219/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (2362592164935399219/256000000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1544285/524288) (1563555/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3035/1024) (9635/524288) (by norm_num) hx2
  have hc2r : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961666411/2000000000) := cos_encl2 _ (3035/1024) (isub (-2468743261/2500000000) (-1961666411/2000000000) (imul_py (-2460620891/2500000000) (-1968164307/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-812237/250000000) (812237/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948791579/10000000000) := sin_encl2 _ (3035/1024) (iadd (317347283/2000000000) (1948791579/10000000000) (imul_nn (1767614729/10000000000) (353582653/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-90439157/5000000000) (90439157/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961666411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1948791579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3201564599/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6090275503/10000000000) := imul_px (-3201564599/5000000000) (-6090275503/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (985250281/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (631817637/5000000000) := imul_nn (985250281/10000000000) (631817637/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1798435401/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3909724497/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (985250281/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (631817637/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3744619985922076213/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (3744619985922076213/256000000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2160799/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (535/256) (30561/1048576) (by norm_num) hx3
  have hc3r : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4705359807/10000000000) := cos_encl2 _ (535/256) (isub (-2606799153/5000000000) (-4705359807/10000000000) (imul_py (-2480266241/5000000000) (-4958425631/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-7908307/312500000) (7908307/312500000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4413748469/5000000000) := sin_encl2 _ (535/256) (iadd (2133664319/2500000000) (4413748469/5000000000) (imul_nn (867923319/1000000000) (135670641/156250000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-72287957/5000000000) (72287957/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4705359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413748469/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2623837211/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-276364251/1250000000) := imul_px (-2623837211/10000000000) (-276364251/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2005095689/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (111064919/250000000) := imul_nn (2005095689/5000000000) (111064919/250000000) hp3 hs3 (by norm_num)
  have hS3 : (973033591/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1698810489/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4995441659/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2853116017/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4725184329873968343/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (4725184329873968343/256000000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1544285/262144) (1563555/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3035/512) (9635/262144) (by norm_num) hx4
  have hc4r : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9502807407/10000000000) := cos_encl2 _ (3035/512) (isub (924065339/1000000000) (9502807407/10000000000) (imul_nn (4684282129/5000000000) (9374896539/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-31977717/2500000000) (31977717/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1566605071/5000000000) := sin_encl2 _ (3035/512) (iadd (-1912351049/5000000000) (-1566605071/5000000000) (imul_py (-3480131449/10000000000) (-3477780791/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-344570649/10000000000) (344570649/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9502807407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1566605071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1781378901/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3995439817/10000000000) := imul_nn (1781378901/5000000000) (3995439817/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-201011217/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1208017269/10000000000) := imul_px (-201011217/1250000000) (-1208017269/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4535791393/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2847125153/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3387351923/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (899642953/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (10971538249056899439/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (10971538249056899439/512000000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1352169/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5369/2048) (22295/524288) (by norm_num) hx5
  have hc5r : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229496841/5000000000) := cos_encl2 _ (5369/2048) (isub (-355577517/400000000) (-4229496841/5000000000) (imul_py (-1084767377/1250000000) (-8670292591/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-211298909/10000000000) (211298909/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1334481419/2500000000) := sin_encl2 _ (5369/2048) (iadd (4595368771/10000000000) (1334481419/2500000000) (imul_nn (2482200443/5000000000) (4968893561/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-73806423/2000000000) (73806423/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4229496841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1334481419/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-812752377/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2797542319/10000000000) := imul_px (-812752377/2500000000) (-2797542319/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1519771629/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1952164723/10000000000) := imul_nn (1519771629/10000000000) (1952164723/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (256956377/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2896707987/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (153347611/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (201574359/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12214424301721283857/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (12214424301721283857/512000000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2624973/524288) (2674739/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10351/2048) (24883/524288) (by norm_num) hx6
  have hc6r : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1899540457/5000000000) := cos_encl2 _ (10351/2048) (isub (1450503537/5000000000) (1899540457/5000000000) (imul_nn (3348156433/10000000000) (670386311/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-447149359/10000000000) (447149359/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1850359757/2000000000) := sin_encl2 _ (10351/2048) (iadd (-9580578837/10000000000) (-1850359757/2000000000) (imul_py (-9421494301/10000000000) (-9410883321/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-19885567/1250000000) (19885567/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1899540457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1850359757/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (42319411/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1239750249/10000000000) := imul_nn (42319411/500000000) (1239750249/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3126420643/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-539854837/2000000000) := imul_px (-3126420643/10000000000) (-539854837/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (426234021/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1034114559/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1780702909/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3751105303/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13265269486103701643/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (832363066258791261/32000000000000000) := imul_nn (13265269486103701643/512000000000000000) (832363066258791261/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (406683/524288) (460645/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (847/1024) (26981/524288) (by norm_num) hx7
  have hc7r : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (285941453/400000000) := cos_encl2 _ (847/1024) (isub (638204471/1000000000) (285941453/400000000) (imul_nn (3380404163/5000000000) (6769772709/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-11836363/312500000) (11836363/312500000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7708426449/10000000000) := sin_encl2 _ (847/1024) (iadd (1750476503/2500000000) (7708426449/10000000000) (imul_nn (735029323/1000000000) (7360039231/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-174193609/5000000000) (174193609/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (285941453/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7708426449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (66990727/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (529628161/2500000000) := imul_nn (66990727/400000000) (529628161/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1837431401/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (14277747/62500000) := imul_nn (1837431401/10000000000) (14277747/62500000) hp7 hs7 (by norm_num)
  have hS7 : (95148457/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1221674/1953125) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (361813431/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6035544823/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14175552989625068117/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (3557924477815723897/128000000000000000) := imul_nn (14175552989625068117/512000000000000000) (3557924477815723897/128000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (669485/262144) (698323/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (5343/2048) (14419/262144) (by norm_num) hx8
  have hc8r : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-520123827/625000000) := cos_encl2 _ (5343/2048) (isub (-8893707059/10000000000) (-520123827/625000000) (imul_py (-2153589933/2500000000) (-8601328559/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-279347327/10000000000) (279347327/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5552487149/10000000000) := sin_encl2 _ (5343/2048) (iadd (4597153969/10000000000) (5552487149/10000000000) (imul_nn (1014195849/2000000000) (5078661873/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-118456319/2500000000) (118456319/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8893707059/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-520123827/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4597153969/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (5552487149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-242466517/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-996144003/5000000000) := imul_px (-242466517/1000000000) (-996144003/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (68785113/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1513758223/10000000000) := imul_nn (68785113/625000000) (1513758223/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (138127311/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2131341437/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2359348059/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3774651523/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3744619985923657757/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (3759451251823796921/128000000000000000) := imul_nn (3744619985923657757/128000000000000000) (3759451251823796921/128000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2161167/524288) (2222065/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (8561/2048) (30449/524288) (by norm_num) hx9
  have hc9r : (-5574856879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4565418623/10000000000) := cos_encl2 _ (8561/2048) (isub (-5574856879/10000000000) (-4565418623/10000000000) (imul_py (-2537208327/5000000000) (-158308089/312500000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-20017609/400000000) (20017609/400000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8911567303/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1661524589/2000000000) := sin_encl2 _ (8561/2048) (iadd (-8911567303/10000000000) (-1661524589/2000000000) (imul_py (-2154215281/2500000000) (-2150582281/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-294706179/10000000000) (294706179/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-5574856879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4565418623/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8911567303/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1661524589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-352998171/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-100794911/1000000000) := imul_px (-352998171/2500000000) (-100794911/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-225711047/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-183414969/1000000000) := imul_px (-225711047/1000000000) (-183414969/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-15359787/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (813683441/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (153849103/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1428788339/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-610262581/5000000000) (11519841/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (32774666723/10000000000) (76395526501/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-3176983539/2500000000) (-907154199/1000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (3769241481/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (2104234511/312500000) := iadd (3769241481/2000000000) (2104234511/312500000) (iadd (31554141561/10000000000) (38203523171/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-205317153/5000000000) (21753318243/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-2143182509/10000000000) (-153849103/2000000000) hM hI9 (by norm_num)
  have f3 := icmul (-2031399423/1000000000) (-1650734721/1000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (16865958419/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (2638552529/400000000) := isub (16865958419/10000000000) (2638552529/400000000) (isub (358611209/10000000000) (9129963799/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (9843253/312500000) (529497257/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-30171218861/10000000000) (-24420700071/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-5971246953/2000000000) (-11945601407/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4718592739/2500000000) (-13420291177/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (286585889/5000000000) (846416427/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-19720787383/10000000000) (-2798692591/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-25/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-894697570801/5000000000) (-887349872589/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8321533203/2500000000) (5133/1024) hT h2s (by norm_num)
  have g1 := imul_nx (89440351433/5000000000) (252661284873/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-11314207073/10000000000) (-6105175017/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (167566495793/10000000000) (7704878433/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-7077889109/10000000000) (-1677536397/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (162753249373/5000000000) (100971562727/2500000000) hw hi9 (by norm_num)
  have hZI := isub (-410964140017/10000000000) (-16443078577/500000000) g3 g4 (by norm_num)
  have hPR2 : (32343350439/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (84546548679/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20057466377/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (36389596183/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (32343350439/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20057466377/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (11/16) (1711/128) (132791/524288) (32343350439/10000000000) (20057466377/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3395/256) ≤ t) (h4 : t ≤ (6817/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3395/256) ≤ t ∧ t ≤ (6817/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (235323467799785253/25600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2362592164941602689/256000000000000000) := imul_nn (235323467799785253/25600000000000000) (2362592164941602689/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1525049/524288) (1544391/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (5995/2048) (9671/524288) (by norm_num) hx2
  have hc2r : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4865128691/5000000000) := cos_encl2 _ (5995/2048) (isub (-2452598047/2500000000) (-4865128691/5000000000) (imul_py (-4885577977/5000000000) (-610593351/625000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-19618117/5000000000) (19618117/5000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2307328309/10000000000) := sin_encl2 _ (5995/2048) (iadd (973244779/5000000000) (2307328309/10000000000) (imul_nn (425345599/2000000000) (132943117/625000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-180238437/10000000000) (180238437/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2452598047/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4865128691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (973244779/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2307328309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6091557623/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-578564431/1000000000) := imul_px (-6091557623/10000000000) (-578564431/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (578694673/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (358171801/2500000000) := imul_nn (578694673/5000000000) (358171801/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3908442377/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (421435569/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (578694673/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (358171801/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (372978872002506931/25600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7489239971856566183/512000000000000000) := imul_nn (372978872002506931/25600000000000000) (7489239971856566183/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1050209/524288) (1080735/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2081/1024) (15263/524288) (by norm_num) hx3
  have hc3r : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4189733071/10000000000) := cos_encl2 _ (2081/1024) (isub (-1178241161/2500000000) (-4189733071/10000000000) (imul_py (-1113073047/2500000000) (-4450405527/10000000000) pt27.1 hd3.1 (by norm_num)) (imul_px (-32584057/1250000000) (32584057/1250000000) pt27.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4541890413/5000000000) := sin_encl2 _ (2081/1024) (iadd (441037873/500000000) (4541890413/5000000000) (imul_nn (8950371977/10000000000) (8954166309/10000000000) pt27.2 hd3.1 (by norm_num)) (imul_nx (-129614517/10000000000) (129614517/10000000000) pt27.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1178241161/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4189733071/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (441037873/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4541890413/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2214488709/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1837999023/10000000000) := imul_px (-2214488709/10000000000) (-1837999023/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (483698583/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2134105769/5000000000) := imul_nn (483698583/1250000000) (2134105769/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (423488417/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2376356667/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (502697801/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2850449371/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (470646935599886241/25600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (472518432988017863/25600000000000000) := imul_nn (470646935599886241/25600000000000000) (472518432988017863/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3050451/524288) (3088941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (11991/2048) (19245/524288) (by norm_num) hx4
  have hc4r : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4624773797/5000000000) := cos_encl2 _ (11991/2048) (isub (446928819/500000000) (4624773797/5000000000) (imul_nn (9090997623/10000000000) (9097126351/10000000000) pt30.1 hd4.1 (by norm_num)) (imul_nx (-152421243/10000000000) (152421243/10000000000) pt30.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-953914731/2500000000) := sin_encl2 _ (11991/2048) (iadd (-4486311443/10000000000) (-953914731/2500000000) (imul_py (-4152383913/10000000000) (-2074793227/5000000000) pt30.2 hd4.1 (by norm_num)) (imul_px (-33392753/1000000000) (33392753/1000000000) pt30.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (446928819/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4624773797/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4486311443/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-953914731/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (15801313/50000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3566189743/10000000000) := imul_nn (15801313/50000000) (3566189743/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-216213789/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-674519279/5000000000) := imul_px (-216213789/1250000000) (-674519279/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1213554067/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (594254641/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1648633849/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (543982523/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (1092808342542120393/51200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1097153824906932683/51200000000000000) := imul_nn (1092808342542120393/51200000000000000) (1097153824906932683/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2615157/1048576) (2704523/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5195/2048) (44683/1048576) (by norm_num) hx5
  have hc5r : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1993839503/2500000000) := cos_encl2 _ (5195/2048) (isub (-4233769757/5000000000) (-1993839503/2500000000) (imul_py (-822518273/1000000000) (-2054428699/2500000000) pt33.1 hd5.1 (by norm_num)) (imul_px (-15147299/625000000) (15147299/625000000) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207577359/2000000000) := sin_encl2 _ (5195/2048) (iadd (1066344621/2000000000) (1207577359/2000000000) (imul_nn (284111153/500000000) (142184671/250000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-70099991/2000000000) (70099991/2000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4233769757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1993839503/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1066344621/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1207577359/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-87511597/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1192593499/5000000000) := imul_px (-87511597/312500000) (-1192593499/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1594556207/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1996840249/10000000000) := imul_nn (1594556207/10000000000) (1996840249/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (513461291/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (889339853/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (978364781/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6348700433/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (1216604679605215159/51200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2442884860346743613/102400000000000000) := imul_nn (1216604679605215159/51200000000000000) (2442884860346743613/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2575407/524288) (2624977/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10157/2048) (24785/524288) (by norm_num) hx6
  have hc6r : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (363018969/1250000000) := cos_encl2 _ (10157/2048) (isub (496165079/2500000000) (363018969/1250000000) (imul_nn (1221519791/5000000000) (1222886243/5000000000) pt36.1 hd6.1 (by norm_num)) (imul_nx (-229189633/5000000000) (229189633/5000000000) pt36.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9569842919/10000000000) := sin_encl2 _ (10157/2048) (iadd (-1226489833/1250000000) (-9569842919/10000000000) (imul_py (-4848149053/5000000000) (-9685463477/10000000000) pt36.2 hd6.1 (by norm_num)) (imul_px (-57810279/5000000000) (57810279/5000000000) pt36.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (496165079/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (363018969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1226489833/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9569842919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (258846613/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (847306567/10000000000) := imul_nn (258846613/5000000000) (847306567/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-357836979/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-624066851/2500000000) := imul_px (-357836979/1250000000) (-624066851/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (257153839/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4404665979/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2029128073/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3852433029/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (1321272991207923341/51200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3316317371529035667/128000000000000000) := imul_nn (1321272991207923341/51200000000000000) (3316317371529035667/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (705927/1048576) (813689/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (371/512) (53881/1048576) (by norm_num) hx7
  have hc7r : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7828185411/10000000000) := cos_encl2 _ (371/512) (isub (7137097483/10000000000) (7828185411/10000000000) (imul_nn (934712359/1250000000) (3743792011/5000000000) pt39.1 hd7.1 (by norm_num)) (imul_px (-340601389/10000000000) (340601389/10000000000) pt39.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1402635809/2000000000) := sin_encl2 _ (371/512) (iadd (1246986051/2000000000) (1402635809/2000000000) (imul_nn (1323935841/2000000000) (1325686019/2000000000) pt39.2 hd7.1 (by norm_num)) (imul_px (-7694979/200000000) (7694979/200000000) pt39.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (7137097483/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (7828185411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1246986051/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1402635809/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (414608147/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (102713247/500000000) := imul_nn (414608147/2500000000) (102713247/500000000) hp7 hc7 (by norm_num)
  have hi7 : (724398927/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (460097937/2500000000) := imul_nn (724398927/5000000000) (460097937/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2114985489/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6458930919/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3477925927/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5692824777/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2018415913/10000000000) (-132186593/1250000000) hM hS7 (by norm_num)
  have e2 := imul_nn (46123275477/10000000000) (75796848643/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (2902257029/2500000000) (718992729/500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (174105899/31250000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (89119210479/10000000000) := iadd (174105899/31250000) (89119210479/10000000000) (iadd (11026214891/2500000000) (74739355899/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5609668543/1000000000) (85997132959/10000000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1779007743/10000000000) (-869481481/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (5070792489/5000000000) (3220685559/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (1763336987/400000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (19408638931/2500000000) := isub (1763336987/400000000) (19408638931/2500000000) (isub (56966166911/10000000000) (43888070351/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-320978897/5000000000) (-414608147/10000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (3842709933/2000000000) (24503809661/10000000000) hT hi7 (by norm_num)
  have hY := iadd (18571591871/10000000000) (12044600757/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21993666547/10000000000) (109405657/40000000) hT hr7 (by norm_num)
  have v2 := imul_py (-287561211/5000000000) (-362199463/10000000000) hM hi7 (by norm_num)
  have hYI := isub (2235586601/1000000000) (872704271/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1775090370179/10000000000) (-1760450592041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (777053833/156250000) (6817/1024) hT h2s (by norm_num)
  have g1 := imul_py (-4558132391/125000000) (-14597943157/500000000) hw hr7 (by norm_num)
  have g2 := imul_nn (1801270281/2500000000) (12251904831/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-89361377539/2500000000) (-279706958309/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1649524991/2000000000) (109405657/80000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-81671541731/2500000000) (-127526851991/5000000000) hw hi7 (by norm_num)
  have hZI := isub (263301328937/10000000000) (340361874049/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3941398323/1000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (76503569803/10000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (33254695969/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (2203392181/312500000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3941398323/1000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (33254695969/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (11/16) (3/4) (6817/512) (4402661/16777216) (3941398323/1000000000) (33254695969/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (6817/512) ≤ t) (h4 : t ≤ (1711/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6817/512) ≤ t ∧ t ≤ (1711/128) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp25 rp26 h1 h2
  have hx2r : (2362592164935399219/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (592987412969793487/64000000000000000) := imul_nn (2362592164935399219/256000000000000000) (592987412969793487/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1544285/524288) (1563555/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3035/1024) (9635/524288) (by norm_num) hx2
  have hc2r : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961666411/2000000000) := cos_encl2 _ (3035/1024) (isub (-2468743261/2500000000) (-1961666411/2000000000) (imul_py (-2460620891/2500000000) (-1968164307/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-812237/250000000) (812237/250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1948791579/10000000000) := sin_encl2 _ (3035/1024) (iadd (317347283/2000000000) (1948791579/10000000000) (imul_nn (1767614729/10000000000) (353582653/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-90439157/5000000000) (90439157/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2468743261/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961666411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (317347283/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1948791579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3065828877/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5832067777/10000000000) := imul_px (-3065828877/5000000000) (-5832067777/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (943478897/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (75628833/625000000) := imul_nn (943478897/10000000000) (75628833/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1934171123/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4167932223/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (943478897/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (75628833/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp28 rp29 h1 h2
  have hx3r : (3744619985922076213/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1879725625912657289/128000000000000000) := imul_nn (3744619985922076213/256000000000000000) (1879725625912657289/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2160799/1048576) (2221921/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (535/256) (30561/1048576) (by norm_num) hx3
  have hc3r : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4705359807/10000000000) := cos_encl2 _ (535/256) (isub (-2606799153/5000000000) (-4705359807/10000000000) (imul_py (-2480266241/5000000000) (-4958425631/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-7908307/312500000) (7908307/312500000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4413748469/5000000000) := sin_encl2 _ (535/256) (iadd (2133664319/2500000000) (4413748469/5000000000) (imul_nn (867923319/1000000000) (135670641/156250000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-72287957/5000000000) (72287957/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2606799153/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4705359807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2133664319/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4413748469/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2449722299/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1032099967/5000000000) := imul_px (-2449722299/10000000000) (-1032099967/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3744079031/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (259236937/625000000) := imul_nn (3744079031/10000000000) (259236937/625000000) hp3 hs3 (by norm_num)
  have hS3 : (1418619947/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2103732289/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (585944741/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (33486577/62500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4r : (4725184329873968343/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (118597482593882729/6400000000000000) := imul_nn (4725184329873968343/256000000000000000) (118597482593882729/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1544285/262144) (1563555/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3035/512) (9635/262144) (by norm_num) hx4
  have hc4r : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9502807407/10000000000) := cos_encl2 _ (3035/512) (isub (924065339/1000000000) (9502807407/10000000000) (imul_nn (4684282129/5000000000) (9374896539/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-31977717/2500000000) (31977717/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1566605071/5000000000) := sin_encl2 _ (3035/512) (iadd (-1912351049/5000000000) (-1566605071/5000000000) (imul_py (-3480131449/10000000000) (-3477780791/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-344570649/10000000000) (344570649/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (924065339/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9502807407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1912351049/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1566605071/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (408382863/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1831917397/5000000000) := imul_nn (408382863/1250000000) (1831917397/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-737312461/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1107756583/10000000000) := imul_px (-737312461/5000000000) (-1107756583/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4685682851/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5767567083/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1606466503/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4250095737/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5r : (10971538249056899439/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (275374826817626789/12800000000000000) := imul_nn (10971538249056899439/512000000000000000) (275374826817626789/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1352169/524288) (1396759/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5369/2048) (22295/524288) (by norm_num) hx5
  have hc5r : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4229496841/5000000000) := cos_encl2 _ (5369/2048) (isub (-355577517/400000000) (-4229496841/5000000000) (imul_py (-1084767377/1250000000) (-8670292591/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-211298909/10000000000) (211298909/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1334481419/2500000000) := sin_encl2 _ (5369/2048) (iadd (4595368771/10000000000) (1334481419/2500000000) (imul_nn (2482200443/5000000000) (4968893561/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-73806423/2000000000) (73806423/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-355577517/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4229496841/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4595368771/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1334481419/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2939900671/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-632456929/2500000000) := imul_px (-2939900671/10000000000) (-632456929/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1374335023/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1765350229/10000000000) := imul_nn (1374335023/10000000000) (1765350229/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (87289109/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3237739367/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4587268029/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3007722983/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp37 rp38 h1 h2
  have hx6r : (12214424301721283857/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (613140090370144979/25600000000000000) := imul_nn (12214424301721283857/512000000000000000) (613140090370144979/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2624973/524288) (2674739/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10351/2048) (24883/524288) (by norm_num) hx6
  have hc6r : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1899540457/5000000000) := cos_encl2 _ (10351/2048) (isub (1450503537/5000000000) (1899540457/5000000000) (imul_nn (3348156433/10000000000) (670386311/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-447149359/10000000000) (447149359/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1850359757/2000000000) := sin_encl2 _ (10351/2048) (iadd (-9580578837/10000000000) (-1850359757/2000000000) (imul_py (-9421494301/10000000000) (-9410883321/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-19885567/1250000000) (19885567/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1450503537/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1899540457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9580578837/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1850359757/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (23647493/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (277102101/2500000000) := imul_nn (23647493/312500000) (277102101/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2795200821/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-120665323/500000000) := imul_px (-2795200821/10000000000) (-120665323/500000000) hp6 hs6 (by norm_num)
  have hS6 : (625625489/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4346147771/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (224008401/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1801069753/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp40 rp41 h1 h2
  have hx7r : (13265269486103701643/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (832363066258791261/32000000000000000) := imul_nn (13265269486103701643/512000000000000000) (832363066258791261/32000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (406683/524288) (460645/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (847/1024) (26981/524288) (by norm_num) hx7
  have hc7r : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (285941453/400000000) := cos_encl2 _ (847/1024) (isub (638204471/1000000000) (285941453/400000000) (imul_nn (3380404163/5000000000) (6769772709/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-11836363/312500000) (11836363/312500000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (7708426449/10000000000) := sin_encl2 _ (847/1024) (iadd (1750476503/2500000000) (7708426449/10000000000) (imul_nn (735029323/1000000000) (7360039231/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-174193609/5000000000) (174193609/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (638204471/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (285941453/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1750476503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (7708426449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (185372817/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (468978019/2500000000) := imul_nn (185372817/1250000000) (468978019/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (65080737/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2022837907/10000000000) := imul_nn (65080737/400000000) (2022837907/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (996371123/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6222059847/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3419085633/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5624977413/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-1944393703/10000000000) (-996371123/10000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (4552325539/1000000000) (75190127763/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (1297609719/1250000000) (3282846133/2500000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (53959739439/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (21831285293/2500000000) := iadd (53959739439/10000000000) (21831285293/2500000000) (iadd (43578861687/10000000000) (463710979/62500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (53064546449/10000000000) (20792860153/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-878902721/5000000000) (-53423213/625000000) hM hI7 (by norm_num)
  have f3 := icmul (455565159/400000000) (14159865349/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (9939863127/2500000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (73540117079/10000000000) := isub (9939863127/2500000000) (73540117079/10000000000) (isub (53919317857/10000000000) (42464623027/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-146555631/2500000000) (-185372817/5000000000) hM hr7 (by norm_num)
  have u2 := imul_nn (21662860553/10000000000) (5407930717/2000000000) hT hi7 (by norm_num)
  have hY := iadd (21076638029/10000000000) (26668907951/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (987255073/500000000) (12537834227/5000000000) hT hr7 (by norm_num)
  have v2 := imul_py (-316068423/5000000000) (-203377303/5000000000) hM hi7 (by norm_num)
  have hYI := isub (10075928033/5000000000) (257078053/100000000) v1 v2 (by norm_num)
  have hm := imul_py (-15/64) (-11/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-894580383301/5000000000) (-887232685089/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (24964599609/5000000000) (1711/256) hT h2s (by norm_num)
  have g1 := imul_py (-167815414399/5000000000) (-263150115471/10000000000) hw hr7 (by norm_num)
  have g2 := imul_nn (8123572707/10000000000) (13519826793/10000000000) hwi hi7 (by norm_num)
  have hZ := iadd (-327507256091/10000000000) (-124815144339/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7404413047/10000000000) (12537834227/10000000000) hwi hr7 (by norm_num)
  have g4 := imul_py (-9047955551/250000000) (-14435439259/500000000) hw hi7 (by norm_num)
  have hZI := isub (296113198227/10000000000) (374456056267/10000000000) g3 g4 (by norm_num)
  have hPR2 : (36726389557/10000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (4613439563/625000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (30430706979/10000000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (1698049981/250000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (36726389557/10000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (30430706979/10000000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (11/16) (3/4) (1711/128) (4402661/16777216) (36726389557/10000000000) (30430706979/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1711/128) ≤ t) (h4 : t ≤ (13715/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1711/128) ≤ t ∧ t ≤ (13715/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (592987412968236477/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (950651358139183831/102400000000000000) := imul_nn (592987412968236477/64000000000000000) (950651358139183831/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1563375/524288) (1573137/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3063/1024) (4881/524288) (by norm_num) hx2
  have hc2r : (-1237635889/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4936381839/5000000000) := cos_encl2 _ (3063/1024) (isub (-1237635889/1250000000) (-4936381839/5000000000) (imul_py (-988713963/1000000000) (-247167779/250000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-6973741/5000000000) (6973741/5000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1406043607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (795101249/5000000000) := sin_encl2 _ (3063/1024) (iadd (1406043607/10000000000) (795101249/5000000000) (imul_nn (149809059/1000000000) (299631103/2000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-92046983/10000000000) (92046983/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1237635889/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4936381839/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1406043607/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (795101249/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7001127489/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1707876533/2500000000) := imul_px (-7001127489/10000000000) (-1707876533/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (97291861/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (224888647/2000000000) := imul_nn (97291861/1000000000) (224888647/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2998872511/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (792123467/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (97291861/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (224888647/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (939862812954770779/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3013493507819064257/204800000000000000) := imul_nn (939862812954770779/64000000000000000) (3013493507819064257/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2221561/1048576) (2252295/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4369/2048) (15367/1048576) (by norm_num) hx3
  have hc3r : (-2728517631/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5208520873/10000000000) := cos_encl2 _ (4369/2048) (isub (-2728517631/5000000000) (-5208520873/10000000000) (imul_py (-5333064417/10000000000) (-2666245859/5000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-24794169/2000000000) (24794169/2000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8380156169/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (85373779/100000000) := sin_encl2 _ (4369/2048) (iadd (8380156169/10000000000) (85373779/100000000) (imul_nn (66080569/78125000) (8459221237/10000000000) pt45.2 hd3.1 (by norm_num)) (imul_nx (-78156663/10000000000) (78156663/10000000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2728517631/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5208520873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8380156169/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (85373779/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3150621697/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-36320653/125000000) := imul_px (-3150621697/10000000000) (-36320653/125000000) hp3 hc3 (by norm_num)
  have hi3 : (2337498509/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4929058867/10000000000) := imul_nn (2337498509/5000000000) (4929058867/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-75874593/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (65710407/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1411978907/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3026751051/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (1185974825937268569/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (190130271627714977/10240000000000000) := imul_nn (1185974825937268569/64000000000000000) (190130271627714977/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6254215/1048576) (6292857/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12253/2048) (19321/1048576) (by norm_num) hx4
  have hc4r : (9496428971/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9607052217/10000000000) := cos_encl2 _ (12253/2048) (isub (9496428971/10000000000) (9607052217/10000000000) (imul_nn (1193866223/1250000000) (2388137851/2500000000) pt48.1 hd4.1 (by norm_num)) (imul_nx (-54500813/10000000000) (54500813/10000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1566922663/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1390656851/5000000000) := sin_encl2 _ (12253/2048) (iadd (-1566922663/5000000000) (-1390656851/5000000000) (imul_py (-739457643/2500000000) (-369666057/1250000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-88007377/5000000000) (88007377/5000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9496428971/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9607052217/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1566922663/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1390656851/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (454690433/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2401763627/5000000000) := imul_nn (454690433/1000000000) (2401763627/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1566923037/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1331697141/10000000000) := imul_px (-1566923037/10000000000) (-1331697141/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (549394393/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2533184441/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4080992591/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4721804961/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (2753748268173148737/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (441468819380917757/20480000000000000) := imul_nn (2753748268173148737/128000000000000000) (441468819380917757/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2793511/1048576) (2838489/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1375/512) (22489/1048576) (by norm_num) hx5
  have hc5r : (-9072463269/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4440745503/5000000000) := cos_encl2 _ (1375/512) (isub (-9072463269/10000000000) (-4440745503/5000000000) (imul_py (-280562799/312500000) (-8975944707/10000000000) pt51.1 hd5.1 (by norm_num)) (imul_px (-94453701/10000000000) (94453701/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1052612167/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2298283779/5000000000) := sin_encl2 _ (1375/512) (iadd (1052612167/2500000000) (2298283779/5000000000) (imul_nn (4403001671/10000000000) (880802911/2000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-192553003/10000000000) (192553003/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9072463269/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4440745503/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1052612167/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2298283779/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4057330493/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1888547431/5000000000) := imul_px (-4057330493/10000000000) (-1888547431/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1790607457/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1027824151/5000000000) := imul_nn (1790607457/10000000000) (1027824151/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (337824651/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (64463701/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (366975003/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6777453263/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (3065700451847604031/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (982959244818999227/40960000000000000) := imul_nn (3065700451847604031/128000000000000000) (982959244818999227/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5349023/1048576) (5398881/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (41/8) (24929/1048576) (by norm_num) hx6
  have hc6r : (189555157/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (845563069/2000000000) := cos_encl2 _ (41/8) (isub (189555157/500000000) (845563069/2000000000) (imul_nn (801778523/2000000000) (401002587/1000000000) pt54.1 hd6.1 (by norm_num)) (imul_nx (-8711579/400000000) (8711579/400000000) pt54.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2314026039/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1812569077/2000000000) := sin_encl2 _ (41/8) (iadd (-2314026039/2500000000) (-1812569077/2000000000) (imul_py (-9160769211/10000000000) (-915818033/1000000000) pt54.2 hd6.1 (by norm_num)) (imul_px (-19066989/2000000000) (19066989/2000000000) pt54.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (189555157/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (845563069/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2314026039/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1812569077/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1463432161/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (862999477/5000000000) := imul_nn (1463432161/10000000000) (862999477/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3778789939/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-349841693/1000000000) := imul_px (-3778789939/10000000000) (-349841693/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (450314203/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1507636487/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2092810109/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3279036333/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (3329452265032042469/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1334407884715291893/51200000000000000) := imul_nn (3329452265032042469/128000000000000000) (1334407884715291893/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (14395/16384) (15237/16384) hx7r (by norm_num)
  have hd7 := dtrig _ (463/512) (421/16384) (by norm_num) hx7
  have hc7r : (1494594049/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (399021901/625000000) := cos_encl2 _ (463/512) (isub (1494594049/2500000000) (399021901/625000000) (imul_nn (1545085697/2500000000) (386398989/625000000) pt57.1 hd7.1 (by norm_num)) (imul_px (-197233/9765625) (197233/9765625) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (7698450353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8018767809/10000000000) := sin_encl2 _ (463/512) (iadd (7698450353/10000000000) (8018767809/10000000000) (imul_nn (7857311657/10000000000) (1571981301/2000000000) pt57.2 hd7.1 (by norm_num)) (imul_px (-19857663/1250000000) (19857663/1250000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1494594049/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (399021901/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (7698450353/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8018767809/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (2126300763/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2413058553/10000000000) := imul_nn (2126300763/10000000000) (2413058553/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (684517849/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (606162099/2000000000) := imul_nn (684517849/2500000000) (606162099/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (157102303/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5428331527/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (966176301/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1577461707/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (3557924477812599611/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5703908148830234161/204800000000000000) := imul_nn (3557924477812599611/128000000000000000) (5703908148830234161/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1396419/524288) (1425213/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (5511/2048) (14397/524288) (by norm_num) hx8
  have hc8r : (-9121143089/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8878531731/10000000000) := cos_encl2 _ (5511/2048) (isub (-9121143089/10000000000) (-8878531731/10000000000) (imul_py (-1125191791/1250000000) (-2249535123/2500000000) pt60.1 hd8.1 (by norm_num)) (imul_px (-119608761/10000000000) (119608761/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (4106904277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4602912549/10000000000) := sin_encl2 _ (5511/2048) (iadd (4106904277/10000000000) (4602912549/10000000000) (imul_nn (870817459/2000000000) (4355729531/10000000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-123591509/5000000000) (123591509/5000000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9121143089/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8878531731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (4106904277/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4602912549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-322481237/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2941537651/10000000000) := imul_px (-322481237/1000000000) (-2941537651/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (1360654433/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1627375997/10000000000) := imul_nn (1360654433/10000000000) (1627375997/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (140549041/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (621698469/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3095767969/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (317488913/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (939862812955167731/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6026987015635695473/204800000000000000) := imul_nn (939862812955167731/32000000000000000) (6026987015635695473/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (555479/131072) (563113/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (8739/2048) (3817/131072) (by norm_num) hx9
  have hc9r : (-4570093993/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4042636899/10000000000) := cos_encl2 _ (8739/2048) (isub (-4570093993/10000000000) (-4042636899/10000000000) (imul_py (-86145573/200000000) (-2152726121/5000000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-262815343/10000000000) (262815343/10000000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9150252573/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2223889459/2500000000) := sin_encl2 _ (8739/2048) (iadd (-9150252573/10000000000) (-2223889459/2500000000) (imul_py (-9024818593/10000000000) (-1127623977/1250000000) pt63.2 hd9.1 (by norm_num)) (imul_nx (-6271699/500000000) (6271699/500000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-4570093993/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4042636899/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9150252573/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2223889459/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1523365391/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1258123151/10000000000) := imul_px (-1523365391/10000000000) (-1258123151/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1525042823/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2768417629/10000000000) := imul_px (-1525042823/5000000000) (-2768417629/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-410310093/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (49146829/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (785362573/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1292201299/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-614335363/10000000000) (410310093/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1679694203/400000000) (34614337531/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-13710288519/10000000000) (-11323108359/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (27667731193/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (14578969199/2500000000) := iadd (27667731193/10000000000) (14578969199/2500000000) (iadd (323265779/78125000) (13927797031/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-10991021339/10000000000) (16456268549/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1292201299/5000000000) (-184069353/1250000000) hM hI9 (by norm_num)
  have f3 := icmul (-13725385407/5000000000) (-24915758661/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (7698646073/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (46491441961/10000000000) := isub (7698646073/5000000000) (46491441961/10000000000) (isub (-1903693303/2000000000) (19040671147/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (589745227/10000000000) (95210337/1250000000) hM hr9 (by norm_num)
  have u2 := imul_px (-20425744451/5000000000) (-1480238301/400000000) hT hi9 (by norm_num)
  have hY := iadd (-1610469747/400000000) (-36244274829/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10201638837/5000000000) (-16817568057/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (1297695763/10000000000) (1525042823/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-21928320497/10000000000) (-905763191/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1796529321671/10000000000) (-1789160766601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (52318573/62500000) hT h2s (by norm_num)
  have g1 := imul_nx (56274614533/2500000000) (34209632407/1250000000) hw hr9 (by norm_num)
  have g2 := imul_px (-2553218057/10000000000) (0) hwi hi9 (by norm_num)
  have hZ := iadd (8901809603/400000000) (34209632407/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-255040971/2000000000) (0) hwi hr9 (by norm_num)
  have g4 := imul_nx (495314420737/10000000000) (109591365933/2000000000) hw hi9 (by norm_num)
  have hZI := isub (-13730800863/250000000) (-495314420737/10000000000) g3 g4 (by norm_num)
  have hPR2 : (47850472681/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (80980795479/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9684721127/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (26434678787/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (47850472681/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9684721127/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (1/2) (17/32) (13715/1024) (699051/2097152) (47850472681/10000000000) (9684721127/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13715/1024) ≤ t) (h4 : t ≤ (6871/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13715/1024) ≤ t ∧ t ≤ (6871/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (950651358136687701/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2381307138816745207/256000000000000000) := imul_nn (950651358136687701/102400000000000000) (2381307138816745207/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3146271/1048576) (3165665/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1541/512) (9697/1048576) (by norm_num) hx2
  have hc2r : (-9925389731/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1980130849/2000000000) := cos_encl2 _ (1541/512) (isub (-9925389731/10000000000) (-1980130849/2000000000) (imul_py (-9913233937/10000000000) (-9912810039/10000000000) pt66.1 hd2.1 (by norm_num)) (imul_px (-6077897/5000000000) (6077897/5000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1222723757/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (703065389/5000000000) := sin_encl2 _ (1541/512) (iadd (1222723757/10000000000) (703065389/5000000000) (imul_nn (1314399163/10000000000) (328613843/2500000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-45837703/5000000000) (45837703/5000000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9925389731/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1980130849/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1222723757/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (703065389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-175457801/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-856350643/1250000000) := imul_px (-175457801/250000000) (-856350643/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (423034781/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (994284843/10000000000) := imul_nn (423034781/5000000000) (994284843/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (74542199/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (393649357/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (423034781/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (994284843/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (1506746753907034627/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7548565035444692129/512000000000000000) := imul_nn (1506746753907034627/102400000000000000) (7548565035444692129/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1126145/524288) (1141503/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4429/2048) (7679/524288) (by norm_num) hx3
  have hc3r : (-712515771/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5456413819/10000000000) := cos_encl2 _ (4429/2048) (isub (-712515771/1250000000) (-5456413819/10000000000) (imul_py (-2789284587/5000000000) (-5577970813/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-60778497/5000000000) (60778497/5000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8216774543/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8381078103/10000000000) := sin_encl2 _ (4429/2048) (iadd (8216774543/10000000000) (8381078103/10000000000) (imul_nn (331939249/400000000) (8299371421/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-40853341/5000000000) (40853341/5000000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-712515771/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5456413819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8216774543/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8381078103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1645485169/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1521971537/5000000000) := imul_px (-1645485169/5000000000) (-1521971537/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4583852103/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4838819111/10000000000) := imul_nn (4583852103/10000000000) (4838819111/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-154641189/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (52625891/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1085984333/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2916551977/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (1901302716274650897/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (476261427763043969/25600000000000000) := imul_nn (1901302716274650897/102400000000000000) (476261427763043969/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6292543/1048576) (6331329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1541/256) (19393/1048576) (by norm_num) hx4
  have hc4r : (4802295727/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9702640223/10000000000) := cos_encl2 _ (1541/256) (isub (4802295727/5000000000) (9702640223/10000000000) (imul_nn (9652790261/10000000000) (1206805177/1250000000) pt68.1 hd4.1 (by norm_num)) (imul_nx (-48198807/10000000000) (48198807/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2784655811/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2427099919/10000000000) := sin_encl2 _ (1541/256) (iadd (-2784655811/10000000000) (-2427099919/10000000000) (imul_py (-32576259/125000000) (-260565501/1000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-178555091/10000000000) (178555091/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4802295727/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9702640223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2784655811/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2427099919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (287418293/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4851321269/10000000000) := imul_nn (287418293/625000000) (4851321269/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-696164119/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-581049527/5000000000) := imul_px (-696164119/5000000000) (-581049527/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (428941031/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4956573051/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4037593427/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (46710049/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (4414688193804177081/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1105844789634081629/51200000000000000) := imul_nn (4414688193804177081/204800000000000000) (1105844789634081629/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1418775/524288) (1441257/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2793/1024) (11241/524288) (by norm_num) hx5
  have hc5r : (-2310308791/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9066610449/10000000000) := cos_encl2 _ (2793/1024) (isub (-2310308791/2500000000) (-9066610449/10000000000) (imul_py (-2288743733/2500000000) (-9152870681/10000000000) pt69.1 hd5.1 (by norm_num)) (imul_px (-10782529/1250000000) (10782529/1250000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (382602473/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4219524053/10000000000) := sin_encl2 _ (2793/1024) (iadd (382602473/1000000000) (4219524053/10000000000) (imul_nn (160892481/400000000) (2011618379/5000000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-39257459/2000000000) (39257459/2000000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2310308791/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9066610449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (382602473/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4219524053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-516600951/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-963955481/2500000000) := imul_px (-516600951/1250000000) (-963955481/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (813560377/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (377405851/2000000000) := imul_nn (813560377/5000000000) (377405851/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (78301351/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1100751127/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5664714181/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1311606831/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (4914796224089992903/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2462235862614416219/102400000000000000) := imul_nn (4914796224089992903/204800000000000000) (2462235862614416219/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1349525/262144) (1362027/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (331/64) (6251/262144) (by norm_num) hx6
  have hc6r : (84397799/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2324299539/5000000000) := cos_encl2 _ (331/64) (isub (84397799/200000000) (2324299539/5000000000) (imul_nn (2216807039/5000000000) (88697499/200000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-6678879/312500000) (6678879/312500000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-362742327/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4427252411/5000000000) := sin_encl2 _ (331/64) (iadd (-362742327/400000000) (-4427252411/5000000000) (imul_py (-4481402799/5000000000) (-8960257399/10000000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-105752577/10000000000) (105752577/10000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (84397799/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2324299539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-362742327/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4427252411/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (814475687/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (7591133/40000000) := imul_nn (814475687/5000000000) (7591133/40000000) hp6 hc6 (by norm_num)
  have hi6 : (-925556147/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-3417993827/10000000000) := imul_px (-925556147/2500000000) (-3417993827/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (446388519/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2998534377/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1962489593/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (392505041/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (5337631538856161597/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3342587158541294421/128000000000000000) := imul_nn (5337631538856161597/204800000000000000) (3342587158541294421/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (975077/1048576) (1028891/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/2048) (26907/1048576) (by norm_num) hx7
  have hc7r : (1390002157/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1495254307/2500000000) := cos_encl2 _ (1957/2048) (isub (1390002157/2500000000) (1495254307/2500000000) (imul_nn (1153912571/2000000000) (5771463001/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-209554227/10000000000) (209554227/10000000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8015620359/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8314506419/10000000000) := sin_encl2 _ (1957/2048) (iadd (8015620359/10000000000) (8314506419/10000000000) (imul_nn (8163719071/10000000000) (8166407707/10000000000) pt71.2 hd7.1 (by norm_num)) (imul_px (-18512339/1250000000) (18512339/1250000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1390002157/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1495254307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8015620359/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8314506419/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (39550039/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2260612879/10000000000) := imul_nn (39550039/200000000) (2260612879/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2850877751/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (125703569/400000000) := imul_nn (2850877751/10000000000) (125703569/400000000) hp7 hs7 (by norm_num)
  have hS7 : (1881528013/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (657393407/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (300835459/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6282629553/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (5703908148825225443/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14287842832888275217/512000000000000000) := imul_nn (5703908148825225443/204800000000000000) (14287842832888275217/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2850033/1048576) (2907919/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5623/2048) (28943/1048576) (by norm_num) hx8
  have hc8r : (-466631467/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9116180797/10000000000) := cos_encl2 _ (5623/2048) (isub (-466631467/500000000) (-9116180797/10000000000) (imul_py (-9226162379/10000000000) (-4611323879/5000000000) pt72.1 hd8.1 (by norm_num)) (imul_px (-106466961/10000000000) (106466961/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (450132499/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2055927017/5000000000) := sin_encl2 _ (5623/2048) (iadd (450132499/1250000000) (2055927017/5000000000) (imul_nn (963930583/2500000000) (1928595847/5000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-12733117/500000000) (12733117/500000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-466631467/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9116180797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (450132499/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2055927017/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3299584081/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-302027293/1000000000) := imul_px (-3299584081/10000000000) (-302027293/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (596531829/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (363440131/2500000000) := imul_nn (596531829/5000000000) (363440131/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (92694389/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1119437163/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3003215501/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7736390077/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (1506746753907671003/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15097130070883289681/512000000000000000) := imul_nn (1506746753907671003/51200000000000000) (15097130070883289681/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4504229/1048576) (4565339/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (8857/2048) (30555/1048576) (by norm_num) hx9
  have hc9r : (-63284441/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3509058957/10000000000) := cos_encl2 _ (8857/2048) (isub (-63284441/156250000) (-3509058957/10000000000) (imul_py (-1890217047/5000000000) (-3778829087/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-26977013/1000000000) (26977013/1000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4684019367/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1828757637/2000000000) := sin_encl2 _ (8857/2048) (iadd (-4684019367/5000000000) (-1828757637/2000000000) (imul_py (-9257878703/10000000000) (-1156743527/1250000000) pt73.2 hd9.1 (by norm_num)) (imul_nx (-110160031/10000000000) (110160031/10000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-63284441/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3509058957/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4684019367/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1828757637/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1350068719/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-17063539/156250000) := imul_px (-1350068719/10000000000) (-17063539/156250000) hp9 hc9 (by norm_num)
  have hi9 : (-780670267/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2845670263/10000000000) := imul_px (-780670267/2500000000) (-2845670263/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-443298387/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (114680783/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1441874967/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2445359907/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp75 rp76 h1 h2
  have hx10r : (631599091008010073/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (7910531086984109499/256000000000000000) := imul_nn (631599091008010073/20480000000000000) (7910531086984109499/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (374003/65536) (377997/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (5875/1024) (1997/65536) (by norm_num) hx10
  have hc10r : (8384535623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8704905039/10000000000) := cos_encl2 _ (5875/1024) (isub (8384535623/10000000000) (8704905039/10000000000) (imul_nn (8542736361/10000000000) (8546704301/10000000000) pt74.1 hd10.1 (by norm_num)) (imul_nx (-79100369/5000000000) (79100369/5000000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-2726071397/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2464432751/5000000000) := sin_encl2 _ (5875/1024) (iadd (-2726071397/5000000000) (-2464432751/5000000000) (imul_py (-2595854657/5000000000) (-2594649491/5000000000) pt74.2 hd10.1 (by norm_num)) (imul_px (-6510837/250000000) (6510837/250000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8384535623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8704905039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-2726071397/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2464432751/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2467338611/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2752733953/10000000000) := imul_nn (2467338611/10000000000) (2752733953/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1724119737/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-72521489/500000000) := imul_px (-1724119737/10000000000) (-72521489/500000000) hp10 hs10 (by norm_num)
  have hS10 : (1580741837/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3899541783/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1159630197/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1720145017/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-487442723/2500000000) (-11577699/156250000) hM hS10 (by norm_num)
  have e2 := imul_nn (776578523/500000000) (11542105871/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (2467338611/1000000000) (2752733953/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (19127592839/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (36477395139/5000000000) := iadd (19127592839/5000000000) (36477395139/5000000000) (iadd (848862473/625000000) (11356862687/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (264646903/125000000) (52331546077/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1720145017/10000000000) (-271788327/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (-1724119737/1000000000) (-72521489/50000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (18109813347/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (4455805529/625000000) := isub (18109813347/5000000000) (4455805529/625000000) (isub (10857664447/5000000000) (27025845547/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1376366977/10000000000) (-1156564973/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-11568776087/5000000000) (-9713205289/5000000000) hT hi10 (by norm_num)
  have hY := iadd (-24513919151/10000000000) (-20582975551/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (33046434619/10000000000) (1154421081/312500000) hT hr10 (by norm_num)
  have v2 := imul_nx (679888959/10000000000) (862059869/10000000000) hM hi10 (by norm_num)
  have hYI := isub (128737499/40000000) (36261585633/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-56362477541/312500000) (-179621682167/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2096862793/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-62060362241/1250000000) (-443187511783/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-1446097011/10000000000) (0) hwi hi10 (by norm_num)
  have hZ := iadd (-497928994939/10000000000) (-443187511783/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2308842163/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (65132159237/2500000000) (62192422371/2000000000) hw hi10 (by norm_num)
  have hZI := isub (-62192422371/2000000000) (-51643958957/2000000000) g3 g4 (by norm_num)
  have hPR2 : (44397265161/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (8151852059/1000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (242148171/156250000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (26524434733/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (44397265161/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (242148171/156250000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (1/2) (17/32) (6871/512) (331589/1048576) (44397265161/10000000000) (242148171/156250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1711/128) ≤ t) (h4 : t ≤ (6871/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1711/128) ≤ t ∧ t ≤ (6871/512) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (592987412968236477/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2381307138816745207/256000000000000000) := imul_nn (592987412968236477/64000000000000000) (2381307138816745207/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3127041/1048576) (3165439/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6145/2048) (19199/1048576) (by norm_num) hx2
  have hc2r : (-4963181419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-617075207/625000000) := cos_encl2 _ (6145/2048) (isub (-4963181419/5000000000) (-617075207/625000000) (imul_py (-9900612849/10000000000) (-9898953301/10000000000) pt77.1 hd2.1 (by norm_num)) (imul_px (-25749989/10000000000) (25749989/10000000000) pt77.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (612427017/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1587642159/10000000000) := sin_encl2 _ (6145/2048) (iadd (612427017/5000000000) (1587642159/10000000000) (imul_nn (351532557/2500000000) (281273193/2000000000) pt77.2 hd2.1 (by norm_num)) (imul_nx (-90638097/5000000000) (90638097/5000000000) pt77.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4963181419/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-617075207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (612427017/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1587642159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6868597287/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-334270923/500000000) := imul_px (-6868597287/10000000000) (-334270923/500000000) hp2 hc2 (by norm_num)
  have hi2 : (103672809/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1098577073/10000000000) := imul_nn (103672809/1250000000) (1098577073/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3131402713/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (165729077/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (103672809/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1098577073/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (939862812954770779/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7548565035444692129/512000000000000000) := imul_nn (939862812954770779/64000000000000000) (7548565035444692129/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1110953/524288) (1141335/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4399/2048) (15191/524288) (by norm_num) hx3
  have hc3r : (-1424803611/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5211299553/10000000000) := cos_encl2 _ (4399/2048) (isub (-1424803611/2500000000) (-5211299553/10000000000) (imul_py (-2728201097/5000000000) (-5454111803/10000000000) pt80.1 hd3.1 (by norm_num)) (imul_px (-971249/40000000) (971249/40000000) pt80.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8218581017/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2134573029/2500000000) := sin_encl2 _ (4399/2048) (iadd (8218581017/10000000000) (2134573029/2500000000) (imul_nn (8376677723/10000000000) (838019541/1000000000) pt80.2 hd3.1 (by norm_num)) (imul_nx (-79048353/5000000000) (79048353/5000000000) pt80.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1424803611/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5211299553/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8218581017/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2134573029/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3179394779/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1404543629/5000000000) := imul_px (-3179394779/10000000000) (-1404543629/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (886025107/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (297701131/625000000) := imul_nn (886025107/2000000000) (297701131/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-23996033/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (252747141/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5259508007/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5861795169/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (1185974825937268569/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (476261427763043969/25600000000000000) := imul_nn (1185974825937268569/64000000000000000) (476261427763043969/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6254083/1048576) (6330877/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6145/1024) (38397/1048576) (by norm_num) hx4
  have hc4r : (4748007039/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9706400567/10000000000) := cos_encl2 _ (6145/1024) (isub (4748007039/5000000000) (9706400567/10000000000) (imul_nn (959798769/1000000000) (1920885391/2000000000) pt83.1 hd4.1 (by norm_num)) (imul_nx (-25493403/2500000000) (25493403/2500000000) pt83.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-3136474131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2431212799/10000000000) := sin_encl2 _ (6145/1024) (iadd (-3136474131/10000000000) (-2431212799/10000000000) (imul_py (-2784776989/10000000000) (-2782909941/10000000000) pt83.2 hd4.1 (by norm_num)) (imul_px (-175848571/5000000000) (175848571/5000000000) pt83.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4748007039/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9706400567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-3136474131/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2431212799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4353940263/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (290465121/625000000) := imul_nn (4353940263/10000000000) (290465121/625000000) hp4 hc4 (by norm_num)
  have hi4 : (-1501749419/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1114715627/10000000000) := imul_px (-1501749419/10000000000) (-1114715627/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4305948197/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2576468109/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (939439647/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2373539771/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (2753748268173148737/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1105844789634081629/51200000000000000) := imul_nn (2753748268173148737/128000000000000000) (1105844789634081629/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2793511/1048576) (2882521/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5543/2048) (44505/1048576) (by norm_num) hx5
  have hc5r : (-9247370537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4440721699/5000000000) := cos_encl2 _ (5543/2048) (isub (-9247370537/10000000000) (-4440721699/5000000000) (imul_py (-1813698207/2000000000) (-90603229/100000000) pt86.1 hd5.1 (by norm_num)) (imul_px (-89439751/5000000000) (89439751/5000000000) pt86.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1912931003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4599451049/10000000000) := sin_encl2 _ (5543/2048) (iadd (1912931003/5000000000) (4599451049/10000000000) (imul_nn (4210758469/10000000000) (2107277293/5000000000) pt86.2 hd5.1 (by norm_num)) (imul_nx (-384896463/10000000000) (384896463/10000000000) pt86.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9247370537/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4440721699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1912931003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4599451049/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-393269781/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1795902457/5000000000) := imul_px (-393269781/1000000000) (-1795902457/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1547242867/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1956042639/10000000000) := imul_nn (1547242867/10000000000) (1956042639/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (373250387/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (195141413/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1061000291/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6703122181/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6r : (3065700451847604031/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2462235862614416219/102400000000000000) := imul_nn (3065700451847604031/128000000000000000) (2462235862614416219/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1337237/262144) (1362027/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (659/128) (12395/262144) (by norm_num) hx6
  have hc6r : (3790301277/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2326099087/5000000000) := cos_encl2 _ (659/128) (isub (3790301277/10000000000) (2326099087/5000000000) (imul_nn (843777809/2000000000) (2111805203/5000000000) pt89.1 hd6.1 (by norm_num)) (imul_nx (-53573471/1250000000) (53573471/1250000000) pt89.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-9263982569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8854438673/10000000000) := sin_encl2 _ (659/128) (iadd (-9263982569/10000000000) (-8854438673/10000000000) (imul_py (-9064276869/10000000000) (-9054144373/10000000000) pt89.2 hd6.1 (by norm_num)) (imul_px (-1997057/100000000) (1997057/100000000) pt89.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3790301277/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2326099087/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-9263982569/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8854438673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1383450061/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (897915651/5000000000) := imul_nn (1383450061/10000000000) (897915651/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-715212433/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1615923489/5000000000) := imul_px (-715212433/2000000000) (-1615923489/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (54896889/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1678481303/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (172893929/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3471275203/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7r : (3329452265032042469/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3342587158541294421/128000000000000000) := imul_nn (3329452265032042469/128000000000000000) (3342587158541294421/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (920805/1048576) (1028891/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (119/128) (54043/1048576) (by norm_num) hx7
  have hc7r : (694980891/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1598474641/2500000000) := cos_encl2 _ (119/128) (isub (694980891/1250000000) (1598474641/2500000000) (imul_nn (2986450549/5000000000) (2990422297/5000000000) pt92.1 hd7.1 (by norm_num)) (imul_px (-41305397/1000000000) (41305397/1000000000) pt92.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1923859309/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1664516011/2000000000) := sin_encl2 _ (119/128) (iadd (1923859309/2500000000) (1664516011/2000000000) (imul_nn (1000460813/1250000000) (8014330787/10000000000) pt92.2 hd7.1 (by norm_num)) (imul_px (-77062317/2500000000) (77062317/2500000000) pt92.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (694980891/1250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1598474641/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1923859309/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1664516011/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (74431201/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2274089543/10000000000) := imul_nn (74431201/400000000) (2274089543/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2575523313/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1480027567/5000000000) := imul_nn (2575523313/10000000000) (1480027567/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3617480473/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (5631052149/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4304462603/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6431330337/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (3557924477812599611/128000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14287842832888275217/512000000000000000) := imul_nn (3557924477812599611/128000000000000000) (14287842832888275217/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2792689/1048576) (2907919/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (5567/2048) (57615/1048576) (by norm_num) hx8
  have hc8r : (-233574357/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221944401/250000000) := cos_encl2 _ (5567/2048) (isub (-233574357/250000000) (-221944401/250000000) (imul_py (-455862827/500000000) (-455174689/500000000) pt95.1 hd8.1 (by norm_num)) (imul_px (-11285887/500000000) (11285887/500000000) pt95.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (3600838829/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (576119067/1250000000) := sin_encl2 _ (5567/2048) (iadd (3600838829/10000000000) (576119067/1250000000) (imul_nn (4101795113/10000000000) (1026999063/2500000000) pt95.2 hd8.1 (by norm_num)) (imul_nx (-125239071/2500000000) (125239071/2500000000) pt95.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-233574357/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-221944401/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (3600838829/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (576119067/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1547707221/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-689058181/2500000000) := imul_px (-1547707221/5000000000) (-689058181/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (1117931987/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (381747231/2500000000) := imul_nn (1117931987/10000000000) (381747231/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (522066031/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (114992777/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (542239459/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7958319261/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp99 rp100 h1 h2
  have hx9r : (939862812955167731/32000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15097130070883289681/512000000000000000) := imul_nn (939862812955167731/32000000000000000) (15097130070883289681/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4443813/1048576) (4565339/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4399/1024) (60763/1048576) (by norm_num) hx9
  have hc9r : (-142983713/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1754399403/5000000000) := cos_encl2 _ (4399/1024) (isub (-142983713/312500000) (-1754399403/5000000000) (imul_py (-2022767511/5000000000) (-20193713/50000000) pt98.1 hd9.1 (by norm_num)) (imul_nx (-264971897/5000000000) (264971897/5000000000) pt98.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4689787221/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8895357581/10000000000) := sin_encl2 _ (4399/1024) (iadd (-4689787221/5000000000) (-8895357581/10000000000) (imul_py (-9145143323/10000000000) (-91297887/100000000) pt98.2 hd9.1 (by norm_num)) (imul_nx (-234431119/10000000000) (234431119/10000000000) pt98.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-142983713/312500000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1754399403/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4689787221/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8895357581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-142395211/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-1019522461/10000000000) := imul_px (-142395211/1000000000) (-1019522461/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-729763231/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2584650007/10000000000) := imul_px (-729763231/2500000000) (-2584650007/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-901886079/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (463824241/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1251670833/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2686834627/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp102 rp103 h1 h2
  have hx10r : (393972309411121121/12800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (7910531086984109499/256000000000000000) := imul_nn (393972309411121121/12800000000000000) (7910531086984109499/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (370035/65536) (377997/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1461/256) (3981/65536) (by norm_num) hx10
  have hc10r : (4019614001/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8716583101/10000000000) := cos_encl2 _ (1461/256) (isub (4019614001/5000000000) (8716583101/10000000000) (imul_nn (837016983/1000000000) (8385641273/10000000000) pt101.1 hd10.1 (by norm_num)) (imul_nx (-82735457/2500000000) (82735457/2500000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5957416829/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985717937/2000000000) := sin_encl2 _ (1461/256) (iadd (-5957416829/10000000000) (-985717937/2000000000) (imul_py (-5448029043/10000000000) (-5437977471/10000000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-254693893/5000000000) (254693893/5000000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4019614001/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8716583101/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5957416829/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-985717937/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2201476653/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (513010733/2000000000) := imul_nn (2201476653/10000000000) (513010733/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-175310597/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-674826931/5000000000) := imul_px (-175310597/1000000000) (-674826931/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (649795287/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4420350629/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (46889731/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (125750481/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp105 rp106 h1 h2
  have hx11r : (2051399405878204787/64000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16475938419403736073/512000000000000000) := imul_nn (2051399405878204787/64000000000000000) (16475938419403736073/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (667673/1048576) (800743/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (717/1024) (66535/1048576) (by norm_num) hx11
  have hc11r : (7222900371/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (100700399/125000000) := cos_encl2 _ (717/1024) (isub (7222900371/10000000000) (100700399/125000000) (imul_nn (7631768801/10000000000) (764716349/1000000000) pt104.1 hd11.1 (by norm_num)) (imul_px (-40886843/1000000000) (40886843/1000000000) pt104.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (11612237/19531250) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6928903911/10000000000) := sin_encl2 _ (717/1024) (iadd (11612237/19531250) (6928903911/10000000000) (imul_nn (6430698673/10000000000) (3221835291/5000000000) pt104.2 hd11.1 (by norm_num)) (imul_px (-485233329/10000000000) (485233329/10000000000) pt104.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (7222900371/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (100700399/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (11612237/19531250) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (6928903911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (1874683809/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (2253624427/10000000000) := imul_nn (1874683809/10000000000) (2253624427/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (771564541/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (242289679/1250000000) := imul_nn (771564541/5000000000) (242289679/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (3174274383/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (417123441/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1146682389/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (745291603/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp108 rp109 h1 h2
  have hx12r : (4251675277785664793/128000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17073793590699483803/512000000000000000) := imul_nn (4251675277785664793/128000000000000000) (17073793590699483803/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (943777/524288) (1012575/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3821/2048) (34399/524288) (by norm_num) hx12
  have hc12r : (-3534474023/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2272656849/10000000000) := cos_encl2 _ (3821/2048) (isub (-3534474023/10000000000) (-2272656849/10000000000) (imul_py (-726673403/2500000000) (-145021863/500000000) pt107.1 hd12.1 (by norm_num)) (imul_px (-627780411/10000000000) (627780411/10000000000) pt107.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (2339232557/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (975894633/1000000000) := sin_encl2 _ (3821/2048) (iadd (2339232557/2500000000) (975894633/1000000000) (imul_nn (9547640971/10000000000) (9568235587/10000000000) pt107.2 hd12.1 (by norm_num)) (imul_nx (-190710743/10000000000) (190710743/10000000000) pt107.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-3534474023/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2272656849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (2339232557/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (975894633/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-472041289/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-280843371/5000000000) := imul_px (-472041289/5000000000) (-280843371/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (2312563669/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2606682393/10000000000) := imul_nn (2312563669/10000000000) (2606682393/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (446038361/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3056144157/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4605928447/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (8569015217/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-716283787/2500000000) (-487854457/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (30784154581/5000000000) (57497757379/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1416123867/1250000000) (-842530113/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (23687091539/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (5363978247/500000000) := iadd (23687091539/5000000000) (5363978247/500000000) (iadd (29351587007/5000000000) (28504951461/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14905696009/5000000000) (20506607913/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-4016725883/10000000000) (-403018739/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (6937691007/2500000000) (7820047179/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (546296997/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (58292393507/10000000000) := isub (546296997/10000000000) (58292393507/10000000000) (isub (31826485713/10000000000) (17208631507/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (245737949/10000000000) (442538709/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (30912472169/10000000000) (34981474067/10000000000) hT hi12 (by norm_num)
  have hY := iadd (15579105059/5000000000) (4428001597/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12669514441/10000000000) (-1877042999/2500000000) hT hr12 (by norm_num)
  have v2 := imul_py (-305470593/2500000000) (-202349321/2000000000) hM hi12 (by norm_num)
  have hYI := isub (-2914441959/2500000000) (-785786203/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-901789875031/5000000000) (-1789141235351/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8354492187/10000000000) (2096862793/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (50246845573/5000000000) (170272822007/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (193202951/1000000000) (4372684259/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (6401607541/625000000) (87322753133/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-791844653/5000000000) (-469260749/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-235067978943/5000000000) (-206875150979/5000000000) hw hi12 (by norm_num)
  have hZI := isub (103041653163/2500000000) (469666697137/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1898341651/625000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (92913275897/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25592617/39062500) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (67382851711/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1898341651/625000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (25592617/39062500)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (17/32) (9/16) (6871/512) (4481311/16777216) (1898341651/625000000) (25592617/39062500) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (6871/512) ≤ t) (h4 : t ≤ (13769/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6871/512) ≤ t ∧ t ≤ (13769/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (2381307138810492597/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4771971764571061673/512000000000000000) := imul_nn (2381307138810492597/256000000000000000) (4771971764571061673/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3165221/1048576) (3184603/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6201/2048) (9691/1048576) (by norm_num) hx2
  have hc2r : (-9945853519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-62027793/62500000) := cos_encl2 _ (6201/2048) (isub (-9945853519/10000000000) (-62027793/62500000) (imul_py (-9935362359/10000000000) (-248373451/250000000) pt110.1 hd2.1 (by norm_num)) (imul_px (-262279/250000000) (262279/250000000) pt110.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (521641209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1226977287/10000000000) := sin_encl2 _ (6201/2048) (iadd (521641209/5000000000) (1226977287/10000000000) (imul_nn (283776403/2500000000) (1135154093/10000000000) pt110.2 hd2.1 (by norm_num)) (imul_nx (-45911597/5000000000) (45911597/5000000000) pt110.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9945853519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-62027793/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (521641209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1226977287/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7032782127/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1716817143/2500000000) := imul_px (-7032782127/10000000000) (-1716817143/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (180476067/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (173520833/2000000000) := imul_nn (180476067/2500000000) (173520833/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2967217873/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (783182857/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (180476067/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (173520833/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (3774282517716090019/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15126792602683447231/1024000000000000000) := imul_nn (3774282517716090019/256000000000000000) (15126792602683447231/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2282665/1048576) (2313047/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (561/256) (15191/1048576) (by norm_num) hx3
  have hc3r : (-5933171937/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1424211729/2500000000) := cos_encl2 _ (561/256) (isub (-5933171937/10000000000) (-1424211729/2500000000) (imul_py (-2907657279/5000000000) (-1162940859/2000000000) pt111.1 hd3.1 (by norm_num)) (imul_px (-117857379/10000000000) (117857379/10000000000) pt111.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1610027491/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4109743599/5000000000) := sin_encl2 _ (561/256) (iadd (1610027491/2000000000) (4109743599/5000000000) (imul_nn (2033596367/2500000000) (1627047837/2000000000) pt111.2 hd3.1 (by norm_num)) (imul_nx (-84248013/10000000000) (84248013/10000000000) pt111.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-5933171937/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1424211729/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1610027491/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4109743599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-685103883/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1589036159/5000000000) := imul_px (-685103883/2000000000) (-1589036159/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4490891081/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4745524531/10000000000) := imul_nn (4490891081/10000000000) (4745524531/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-229150771/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-4534089/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5212795349/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (701641087/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (4762614277624180209/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (954394352913600991/51200000000000000) := imul_nn (4762614277624180209/256000000000000000) (954394352913600991/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6330443/1048576) (6369205/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6201/1024) (19381/1048576) (by norm_num) hx4
  have hc4r : (4849464841/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9783976277/10000000000) := cos_encl2 _ (6201/1024) (isub (4849464841/5000000000) (9783976277/10000000000) (imul_nn (9740620921/10000000000) (4871142519/5000000000) pt112.1 hd4.1 (by norm_num)) (imul_nx (-41691239/10000000000) (41691239/10000000000) pt112.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2435701681/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2075179923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2435701681/10000000000) (-2075179923/10000000000) (imul_py (-2255633449/10000000000) (-451049631/2000000000) pt112.2 hd4.1 (by norm_num)) (imul_px (-22508529/1250000000) (22508529/1250000000) pt112.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4849464841/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9783976277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2435701681/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2075179923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1160965493/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (978397861/2000000000) := imul_nn (1160965493/2500000000) (978397861/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1217851131/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-248399809/2500000000) := imul_px (-1217851131/10000000000) (-248399809/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (418556043/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (969329683/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1997472109/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (230976473/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (11058447896328290457/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2216035061631737731/102400000000000000) := imul_nn (11058447896328290457/512000000000000000) (2216035061631737731/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (720535/262144) (731753/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (5673/2048) (5609/262144) (by norm_num) hx5
  have hc5r : (-9395260533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4618876569/5000000000) := cos_encl2 _ (5673/2048) (isub (-9395260533/10000000000) (-4618876569/5000000000) (imul_py (-931757327/1000000000) (-9315440401/10000000000) pt113.1 hd5.1 (by norm_num)) (imul_px (-77687263/10000000000) (77687263/10000000000) pt113.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3430620631/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1915090611/5000000000) := sin_encl2 _ (5673/2048) (iadd (3430620631/10000000000) (1915090611/5000000000) (imul_nn (907496341/2500000000) (3630816489/10000000000) pt113.2 hd5.1 (by norm_num)) (imul_nx (-199364733/10000000000) (199364733/10000000000) pt113.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9395260533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4618876569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3430620631/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1915090611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2100844937/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3928604993/10000000000) := imul_px (-2100844937/5000000000) (-3928604993/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (36474111/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1712909781/10000000000) := imul_nn (36474111/250000000) (1712909781/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-4032361/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (459021711/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2726954329/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6332439241/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (12311179313059548391/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4934147226362668741/204800000000000000) := imul_nn (12311179313059548391/512000000000000000) (4934147226362668741/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2723945/524288) (2748823/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10689/2048) (12439/524288) (by norm_num) hx6
  have hc6r : (185818301/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5061677707/10000000000) := cos_encl2 _ (10689/2048) (isub (185818301/400000000) (5061677707/10000000000) (imul_nn (4852884501/10000000000) (4854250731/10000000000) pt114.1 hd6.1 (by norm_num)) (imul_nx (-6482093/312500000) (6482093/312500000) pt114.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8857952303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3450061/4000000) := sin_encl2 _ (10689/2048) (iadd (-8857952303/10000000000) (-3450061/4000000) (imul_py (-874278273/1000000000) (-8740322073/10000000000) pt114.2 hd6.1 (by norm_num)) (imul_px (-115169573/10000000000) (115169573/10000000000) pt114.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (185818301/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5061677707/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8857952303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3450061/4000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (896613953/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (41328439/200000000) := imul_nn (896613953/5000000000) (41328439/200000000) hp6 hc6 (by norm_num)
  have hi6 : (-3616245073/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-416182477/1250000000) := imul_px (-3616245073/10000000000) (-416182477/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (888549231/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (746116343/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (367532717/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (120119177/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (13370348634152638109/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6698309210588718219/256000000000000000) := imul_nn (13370348634152638109/512000000000000000) (6698309210588718219/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1028797/1048576) (1082691/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/1024) (26947/1048576) (by norm_num) hx7
  have hc7r : (2563209419/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5562565731/10000000000) := cos_encl2 _ (1031/1024) (isub (2563209419/5000000000) (5562565731/10000000000) (imul_nn (2671804867/5000000000) (1069074967/2000000000) pt115.1 hd7.1 (by norm_num)) (imul_px (-13574431/625000000) (13574431/625000000) pt115.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (415564397/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8588816661/10000000000) := sin_encl2 _ (1031/1024) (iadd (415564397/500000000) (8588816661/10000000000) (imul_nn (8448656921/10000000000) (13205387/15625000) pt115.2 hd7.1 (by norm_num)) (imul_px (-137368981/10000000000) (137368981/10000000000) pt115.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2563209419/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5562565731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (415564397/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8588816661/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (911644561/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (105122651/500000000) := imul_nn (911644561/5000000000) (105122651/500000000) hp7 hc7 (by norm_num)
  have hi7 : (73900911/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (324626879/1000000000) := imul_nn (73900911/250000000) (324626879/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (7032007/19531250) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (635864799/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (191748001/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1249849643/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (14287842832875728771/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28631830587401930063/1024000000000000000) := imul_nn (14287842832875728771/512000000000000000) (28631830587401930063/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2907909/1048576) (2965755/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (717/256) (28923/1048576) (by norm_num) hx8
  have hc8r : (-9517034747/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-233226379/250000000) := cos_encl2 _ (717/256) (isub (-9517034747/10000000000) (-233226379/250000000) (imul_py (-4712418813/5000000000) (-9421252281/10000000000) pt116.1 hd8.1 (by norm_num)) (imul_px (-92197121/10000000000) (92197121/10000000000) pt116.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (24650251/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3602485817/10000000000) := sin_encl2 _ (717/256) (iadd (24650251/80000000) (3602485817/10000000000) (imul_nn (208827989/625000000) (417814921/1250000000) pt116.2 hd8.1 (by norm_num)) (imul_nx (-259966449/10000000000) (259966449/10000000000) pt116.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9517034747/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-233226379/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (24650251/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3602485817/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-210298829/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3090800127/10000000000) := imul_px (-210298829/625000000) (-3090800127/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (510428157/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1273671591/10000000000) := imul_nn (510428157/5000000000) (1273671591/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (2945079/125000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (399223653/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5814556339/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3761459903/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (3774282517717684091/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30253585205354681359/1024000000000000000) := imul_nn (3774282517717684091/128000000000000000) (30253585205354681359/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2282665/524288) (2313047/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (561/128) (15191/524288) (by norm_num) hx9
  have hc9r : (-3510574411/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2960913699/10000000000) := cos_encl2 _ (561/128) (isub (-3510574411/10000000000) (-2960913699/10000000000) (imul_py (-3236423319/10000000000) (-3235064791/10000000000) pt117.1 hd9.1 (by norm_num)) (imul_nx (-68537773/2500000000) (68537773/2500000000) pt117.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2388892207/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9364049417/10000000000) := sin_encl2 _ (561/128) (iadd (-2388892207/2500000000) (-9364049417/10000000000) (imul_py (-9461794973/10000000000) (-1182227909/1250000000) pt117.2 hd9.1 (by norm_num)) (imul_nx (-18754771/2000000000) (18754771/2000000000) pt117.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-3510574411/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2960913699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2388892207/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9364049417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1170192029/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-184295259/2000000000) := imul_px (-1170192029/10000000000) (-184295259/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3185191129/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-291421853/1000000000) := imul_px (-3185191129/10000000000) (-291421853/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-934585709/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (107464197/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (262936521/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1152175319/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp75 rp76 h1 h2
  have hx10r : (1582106217395565881/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (15852147072723650661/512000000000000000) := imul_nn (1582106217395565881/51200000000000000) (15852147072723650661/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6047943/1048576) (6112057/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11875/2048) (32057/1048576) (by norm_num) hx10
  have hc10r : (8700848101/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8989956979/10000000000) := cos_encl2 _ (11875/2048) (isub (8700848101/10000000000) (8989956979/10000000000) (imul_nn (138177113/156250000) (1105933731/1250000000) pt118.1 hd10.1 (by norm_num)) (imul_nx (-142487131/10000000000) (142487131/10000000000) pt118.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4931200689/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2194027021/5000000000) := sin_encl2 _ (11875/2048) (iadd (-4931200689/10000000000) (-2194027021/5000000000) (imul_py (-4660716393/10000000000) (-2329269169/5000000000) pt118.2 hd10.1 (by norm_num)) (imul_px (-33810537/1250000000) (33810537/1250000000) pt118.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8700848101/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8989956979/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4931200689/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2194027021/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (160026293/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2842875333/10000000000) := imul_nn (160026293/625000000) (2842875333/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-779691651/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1291283817/10000000000) := imul_px (-779691651/5000000000) (-1291283817/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1625834979/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3917517303/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (267495477/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3317417459/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-489689663/2500000000) (-381055073/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (14359073613/10000000000) (8921390819/2000000000) hT hI10 (by norm_num)
  have e3 := icmul (160026293/62500000) (2842875333/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (38004521841/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (72273597279/10000000000) := iadd (38004521841/10000000000) (72273597279/10000000000) (iadd (12400314961/10000000000) (43844843949/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21818578399/10000000000) (3292254379/625000000) hT hS10 (by norm_num)
  have f2 := imul_py (-165870873/1000000000) (-501554019/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-779691651/500000000) (-1291283817/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (8808242647/2500000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (34964305907/5000000000) := isub (8808242647/2500000000) (34964305907/5000000000) (isub (11160066209/5000000000) (27167389397/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1421437667/10000000000) (-1200197197/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-10483959319/5000000000) (-8664463971/5000000000) hT hi10 (by norm_num)
  have hY := iadd (-4477871261/2000000000) (-18529125139/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (42950807/12500000) (38226123497/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (605289289/10000000000) (779691651/10000000000) hM hi10 (by norm_num)
  have hYI := isub (33580953949/10000000000) (1175651069/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-452670786381/2500000000) (-1803286781311/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1680786133/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-514754645029/10000000000) (-230858639063/5000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-327623729/2500000000) (0) hwi hi10 (by norm_num)
  have hZ := iadd (-103213027989/2000000000) (-230858639063/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2389132719/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (232855503811/10000000000) (56470981247/2000000000) hw hi10 (by norm_num)
  have hZI := isub (-56470981247/2000000000) (-57616592773/2500000000) g3 g4 (by norm_num)
  have hPR2 : (42968541577/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (9952578931/1250000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3517398983/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (12804395437/2500000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (42968541577/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3517398983/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (1/2) (17/32) (13769/1024) (331589/1048576) (42968541577/10000000000) (3517398983/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13769/1024) ≤ t) (h4 : t ≤ (3449/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13769/1024) ≤ t ∧ t ≤ (3449/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (4771971764558531883/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1195332312877158233/128000000000000000) := imul_nn (4771971764558531883/512000000000000000) (1195332312877158233/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (398075/131072) (400517/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6239/2048) (1221/131072) (by norm_num) hx2
  have hc2r : (-9963568881/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9945425937/10000000000) := cos_encl2 _ (6239/2048) (isub (-9963568881/10000000000) (-9945425937/10000000000) (imul_py (-9954713373/10000000000) (-1990856289/2000000000) pt119.1 hd2.1 (by norm_num)) (imul_px (-2213877/2500000000) (2213877/2500000000) pt119.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (10723093/125000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (104335477/1000000000) := sin_encl2 _ (6239/2048) (iadd (10723093/125000000) (104335477/1000000000) (imul_nn (950580481/10000000000) (950621729/10000000000) pt119.2 hd2.1 (by norm_num)) (imul_nx (-92733041/10000000000) (92733041/10000000000) pt119.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9963568881/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9945425937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (10723093/125000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (104335477/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3522654391/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6881785131/10000000000) := imul_px (-3522654391/5000000000) (-6881785131/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (296795823/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (737763407/10000000000) := imul_nn (296795823/5000000000) (737763407/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1477345609/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3118214869/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (296795823/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (737763407/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (7563396301329186941/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3789113783619377551/256000000000000000) := imul_nn (7563396301329186941/512000000000000000) (3789113783619377551/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2312709/1048576) (2343419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4547/2048) (15355/1048576) (by norm_num) hx3
  have hc3r : (-6163861333/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185311193/312500000) := cos_encl2 _ (4547/2048) (isub (-6163861333/10000000000) (-185311193/312500000) (imul_py (-6047233943/10000000000) (-3023292783/5000000000) pt120.1 hd3.1 (by norm_num)) (imul_px (-11662739/1000000000) (11662739/1000000000) pt120.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3937474037/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (805290939/1000000000) := sin_encl2 _ (4547/2048) (iadd (3937474037/5000000000) (805290939/1000000000) (imul_nn (995437721/1250000000) (497772231/625000000) pt120.2 hd3.1 (by norm_num)) (imul_nx (-44276847/5000000000) (44276847/5000000000) pt120.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6163861333/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-185311193/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3937474037/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (805290939/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3558708039/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-827029241/2500000000) := imul_px (-3558708039/10000000000) (-827029241/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (549144879/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4649350761/10000000000) := imul_nn (549144879/1250000000) (4649350761/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-604016821/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-37980419/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2493375339/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (673389271/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (9543943529123466351/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239066462575278511/12800000000000000) := imul_nn (9543943529123466351/512000000000000000) (239066462575278511/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6368915/1048576) (6407533/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12477/2048) (19309/1048576) (by norm_num) hx4
  have hc4r : (978173351/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1231659817/1250000000) := cos_encl2 _ (12477/2048) (isub (978173351/1000000000) (1231659817/1250000000) (imul_nn (1227084211/1250000000) (4909169179/5000000000) pt121.1 hd4.1 (by norm_num)) (imul_nx (-17470089/5000000000) (17470089/5000000000) pt121.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-207822747/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858153117/5000000000) := sin_encl2 _ (12477/2048) (iadd (-207822747/1000000000) (-858153117/5000000000) (imul_py (-237178463/1250000000) (-948553/5000000) pt121.2 hd4.1 (by norm_num)) (imul_px (-90399883/5000000000) (90399883/5000000000) pt121.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (978173351/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1231659817/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-207822747/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-858153117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (585438571/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4926640443/10000000000) := imul_nn (585438571/1250000000) (4926640443/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1039113983/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-41088499/500000000) := imul_px (-1039113983/10000000000) (-41088499/500000000) hp4 hs4 (by norm_num)
  have hS4 : (4079491747/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1184184587/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (789527339/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1141336047/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (22160350616292276423/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (555095135998828051/25600000000000000) := imul_nn (22160350616292276423/1024000000000000000) (555095135998828051/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2926731/1048576) (2971509/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (45/16) (22389/1048576) (by norm_num) hx5
  have hc5r : (-953236549/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348049201/2500000000) := cos_encl2 _ (45/16) (isub (-953236549/1000000000) (-2348049201/2500000000) (imul_py (-4731679867/5000000000) (-14783129/15625000) pt122.1 hd5.1 (by norm_num)) (imul_px (-17251439/2500000000) (17251439/2500000000) pt122.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3029048469/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343390497/1000000000) := sin_encl2 _ (45/16) (iadd (3029048469/10000000000) (343390497/1000000000) (imul_nn (3231108369/10000000000) (323184507/1000000000) pt122.2 hd5.1 (by norm_num)) (imul_nx (-2020599/100000000) (2020599/100000000) pt122.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-953236549/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2348049201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3029048469/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (343390497/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2131502549/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-79885727/200000000) := imul_px (-2131502549/5000000000) (-79885727/200000000) hp5 hc5 (by norm_num)
  have hi5 : (128818499/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (95980599/625000000) := imul_nn (128818499/1000000000) (95980599/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-183513351/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (371225999/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1047164337/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1525258443/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (24670736131788229049/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1235955681874126261/51200000000000000) := imul_nn (24670736131788229049/1024000000000000000) (1235955681874126261/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5497639/1048576) (5547225/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5393/1024) (24793/1048576) (by norm_num) hx6
  have hc6r : (50602157/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5463791409/10000000000) := cos_encl2 _ (5393/1024) (isub (50602157/100000000) (5463791409/10000000000) (imul_nn (5261268007/10000000000) (2631369551/5000000000) pt123.1 hd6.1 (by norm_num)) (imul_nx (-201052307/10000000000) (201052307/10000000000) pt123.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2156896393/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8376339569/10000000000) := sin_encl2 _ (5393/1024) (iadd (-2156896393/2500000000) (-8376339569/10000000000) (imul_py (-4251575507/5000000000) (-8500774127/10000000000) pt123.2 hd6.1 (by norm_num)) (imul_px (-62217279/5000000000) (62217279/5000000000) pt123.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (50602157/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5463791409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2156896393/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8376339569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (97666591/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (446116847/2000000000) := imul_nn (97666591/500000000) (446116847/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1761099109/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-323341367/1000000000) := imul_px (-1761099109/5000000000) (-323341367/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1769818469/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2973036233/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1713623467/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1433810051/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (26793236842329744451/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1677861026023711899/64000000000000000) := imul_nn (26793236842329744451/1024000000000000000) (1677861026023711899/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (270629/262144) (284123/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2167/2048) (6747/262144) (by norm_num) hx7
  have hc7r : (2339664193/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1282381271/2500000000) := cos_encl2 _ (2167/2048) (isub (2339664193/5000000000) (1282381271/2500000000) (imul_nn (4903614387/10000000000) (4905239083/10000000000) pt124.1 hd7.1 (by norm_num)) (imul_px (-224286001/10000000000) (224286001/10000000000) pt124.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (171702823/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8840527219/10000000000) := sin_encl2 _ (2167/2048) (iadd (171702823/200000000) (8840527219/10000000000) (imul_nn (8711391029/10000000000) (435713867/500000000) pt124.2 hd7.1 (by norm_num)) (imul_px (-126249879/10000000000) (126249879/10000000000) pt124.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2339664193/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1282381271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (171702823/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8840527219/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1664274577/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (969389489/5000000000) := imul_nn (1664274577/10000000000) (969389489/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (610687303/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1670703237/5000000000) := imul_nn (610687303/2000000000) (1670703237/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1717046523/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4911815211/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2383529991/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (388064161/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (28631830587376787869/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7171993877256827423/256000000000000000) := imul_nn (28631830587376787869/1024000000000000000) (7171993877256827423/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1482701/524288) (1511475/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (731/256) (14387/524288) (by norm_num) hx8
  have hc8r : (-1934179787/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4756195069/5000000000) := cos_encl2 _ (731/256) (isub (-1934179787/2000000000) (-4756195069/5000000000) (imul_py (-299795329/312500000) (-1917967709/2000000000) pt125.1 hd8.1 (by norm_num)) (imul_px (-77448407/10000000000) (77448407/10000000000) pt125.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (127902083/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3085612521/10000000000) := sin_encl2 _ (731/256) (iadd (127902083/500000000) (3085612521/10000000000) (imul_nn (1410647887/5000000000) (2822358407/10000000000) pt125.2 hd8.1 (by norm_num)) (imul_nx (-131627057/5000000000) (131627057/5000000000) pt125.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1934179787/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4756195069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (127902083/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3085612521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-854795123/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3151540659/10000000000) := imul_px (-854795123/2500000000) (-3151540659/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (211875569/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (109092921/1000000000) := imul_nn (211875569/2500000000) (109092921/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (7456277/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (220034319/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2807281129/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3649977893/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (7563396301332381349/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7578227567235695839/256000000000000000) := imul_nn (7563396301332381349/256000000000000000) (7578227567235695839/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4626079/1048576) (4687201/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9095/2048) (30561/1048576) (by norm_num) hx9
  have hc9r : (-2962267347/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2399571079/10000000000) := cos_encl2 _ (9095/2048) (isub (-2962267347/10000000000) (-2399571079/10000000000) (imul_py (-1340744329/5000000000) (-335043721/1250000000) pt126.1 hd9.1 (by norm_num)) (imul_nx (-280778689/10000000000) (280778689/10000000000) pt126.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9711927521/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2387882643/2500000000) := sin_encl2 _ (9095/2048) (iadd (-9711927521/10000000000) (-2387882643/2500000000) (imul_py (-1204221861/1250000000) (-1925936641/2000000000) pt126.2 hd9.1 (by norm_num)) (imul_nx (-78152633/10000000000) (78152633/10000000000) pt126.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2962267347/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2399571079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9711927521/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2387882643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-24685573/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-373389449/5000000000) := imul_px (-24685573/250000000) (-373389449/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1618655359/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-743141299/2500000000) := imul_px (-1618655359/5000000000) (-743141299/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-486255183/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (506747827/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (118862577/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (432739059/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp75 rp76 h1 h2
  have hx10r : (3170429414542213159/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3970807992869770581/128000000000000000) := imul_nn (3170429414542213159/102400000000000000) (3970807992869770581/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6111605/1048576) (6175371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11999/2048) (31883/1048576) (by norm_num) hx10
  have hc10r : (4491944253/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (369538123/400000000) := cos_encl2 _ (11999/2048) (isub (4491944253/5000000000) (369538123/400000000) (imul_nn (9109064427/10000000000) (4556638577/5000000000) pt127.1 hd10.1 (by norm_num)) (imul_nx (-125175921/10000000000) (125175921/10000000000) pt127.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4393914963/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959453833/2500000000) := sin_encl2 _ (11999/2048) (iadd (-4393914963/10000000000) (-959453833/2500000000) (imul_py (-4116816673/10000000000) (-2057456811/5000000000) pt127.2 hd10.1 (by norm_num)) (imul_px (-27709829/1000000000) (27709829/1000000000) pt127.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4491944253/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (369538123/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4393914963/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-959453833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2643711707/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (584291347/2000000000) := imul_nn (2643711707/10000000000) (584291347/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1389478559/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1129363673/10000000000) := imul_px (-1389478559/10000000000) (-1129363673/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1671201341/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3934952389/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (987772981/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3198026917/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-393495239/2000000000) (-195843907/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (1328188103/1000000000) (43085917331/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (2643711707/1000000000) (584291347/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7550304381/2000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (71517109053/10000000000) := iadd (7550304381/2000000000) (71517109053/10000000000) (iadd (2262880967/2000000000) (42302541703/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2808932039/1250000000) (26507130449/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1599013459/10000000000) (-57877323/1250000000) hM hI10 (by norm_num)
  have f3 := icmul (-1389478559/1000000000) (-1129363673/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (17114055813/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (68508059947/10000000000) := isub (17114055813/5000000000) (68508059947/10000000000) (isub (1433404681/625000000) (54613274357/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-91295523/625000000) (-619619931/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-18719966993/10000000000) (-15185750403/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-20180695361/10000000000) (-3284998053/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3554811181/1000000000) (1967989117/500000000) hT hr10 (by norm_num)
  have v2 := imul_nx (529389221/10000000000) (8684241/125000000) hM hi10 (by norm_num)
  have hYI := isub (3485337253/1000000000) (38830393119/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1817780914307/10000000000) (-1810370645523/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (8420410157/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-265528414743/5000000000) (-478609806957/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-584998969/5000000000) (0) hwi hi10 (by norm_num)
  have hZ := iadd (-16632088357/312500000) (-478609806957/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2459986397/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (204456684171/10000000000) (252576760539/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-252576760539/10000000000) (-100998348887/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1661151739/400000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (77619041677/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1588513591/1250000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (12349516967/2500000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1661151739/400000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1588513591/1250000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (1/2) (17/32) (3449/256) (331589/1048576) (1661151739/400000000) (1588513591/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (6871/512) ≤ t) (h4 : t ≤ (13769/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6871/512) ≤ t ∧ t ≤ (13769/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (2381307138810492597/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4771971764571061673/512000000000000000) := imul_nn (2381307138810492597/256000000000000000) (4771971764571061673/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3165221/1048576) (3184603/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6201/2048) (9691/1048576) (by norm_num) hx2
  have hc2r : (-9945853519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-62027793/62500000) := cos_encl2 _ (6201/2048) (isub (-9945853519/10000000000) (-62027793/62500000) (imul_py (-9935362359/10000000000) (-248373451/250000000) pt110.1 hd2.1 (by norm_num)) (imul_px (-262279/250000000) (262279/250000000) pt110.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (521641209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1226977287/10000000000) := sin_encl2 _ (6201/2048) (iadd (521641209/5000000000) (1226977287/10000000000) (imul_nn (283776403/2500000000) (1135154093/10000000000) pt110.2 hd2.1 (by norm_num)) (imul_nx (-45911597/5000000000) (45911597/5000000000) pt110.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9945853519/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-62027793/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (521641209/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1226977287/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6882083963/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3360058447/5000000000) := imul_px (-6882083963/10000000000) (-3360058447/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (706435319/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (849013179/10000000000) := imul_nn (706435319/10000000000) (849013179/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3117916037/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1639941553/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (706435319/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (849013179/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (3774282517716090019/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15126792602683447231/1024000000000000000) := imul_nn (3774282517716090019/256000000000000000) (15126792602683447231/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2282665/1048576) (2313047/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (561/256) (15191/1048576) (by norm_num) hx3
  have hc3r : (-5933171937/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1424211729/2500000000) := cos_encl2 _ (561/256) (isub (-5933171937/10000000000) (-1424211729/2500000000) (imul_py (-2907657279/5000000000) (-1162940859/2000000000) pt111.1 hd3.1 (by norm_num)) (imul_px (-117857379/10000000000) (117857379/10000000000) pt111.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1610027491/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4109743599/5000000000) := sin_encl2 _ (561/256) (iadd (1610027491/2000000000) (4109743599/5000000000) (imul_nn (2033596367/2500000000) (1627047837/2000000000) pt111.2 hd3.1 (by norm_num)) (imul_nx (-84248013/10000000000) (84248013/10000000000) pt111.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-5933171937/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1424211729/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1610027491/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4109743599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3309911579/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3070815623/10000000000) := imul_px (-3309911579/10000000000) (-3070815623/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2169664047/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (91707357/200000000) := imul_nn (2169664047/5000000000) (91707357/200000000) hp3 hs3 (by norm_num)
  have hS3 : (-95997771/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (209067483/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5045763413/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5434381029/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (4762614277624180209/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (954394352913600991/51200000000000000) := imul_nn (4762614277624180209/256000000000000000) (954394352913600991/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6330443/1048576) (6369205/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (6201/1024) (19381/1048576) (by norm_num) hx4
  have hc4r : (4849464841/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9783976277/10000000000) := cos_encl2 _ (6201/1024) (isub (4849464841/5000000000) (9783976277/10000000000) (imul_nn (9740620921/10000000000) (4871142519/5000000000) pt112.1 hd4.1 (by norm_num)) (imul_nx (-41691239/10000000000) (41691239/10000000000) pt112.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-2435701681/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2075179923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2435701681/10000000000) (-2075179923/10000000000) (imul_py (-2255633449/10000000000) (-451049631/2000000000) pt112.2 hd4.1 (by norm_num)) (imul_px (-22508529/1250000000) (22508529/1250000000) pt112.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4849464841/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9783976277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-2435701681/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2075179923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (555872181/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (187383413/400000000) := imul_nn (555872181/1250000000) (187383413/400000000) hp4 hc4 (by norm_num)
  have hi4 : (-583109159/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-475736943/5000000000) := imul_px (-583109159/5000000000) (-475736943/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2127490953/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (611706601/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (775909019/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4482907143/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (11058447896328290457/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2216035061631737731/102400000000000000) := imul_nn (11058447896328290457/512000000000000000) (2216035061631737731/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (720535/262144) (731753/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (5673/2048) (5609/262144) (by norm_num) hx5
  have hc5r : (-9395260533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4618876569/5000000000) := cos_encl2 _ (5673/2048) (isub (-9395260533/10000000000) (-4618876569/5000000000) (imul_py (-931757327/1000000000) (-9315440401/10000000000) pt113.1 hd5.1 (by norm_num)) (imul_px (-77687263/10000000000) (77687263/10000000000) pt113.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3430620631/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1915090611/5000000000) := sin_encl2 _ (5673/2048) (iadd (3430620631/10000000000) (1915090611/5000000000) (imul_nn (907496341/2500000000) (3630816489/10000000000) pt113.2 hd5.1 (by norm_num)) (imul_nx (-199364733/10000000000) (199364733/10000000000) pt113.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9395260533/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4618876569/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3430620631/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1915090611/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-998898021/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3735902559/10000000000) := imul_px (-998898021/2500000000) (-3735902559/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (173425077/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (814444779/5000000000) := imul_nn (173425077/1250000000) (814444779/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (129694911/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1157750249/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5266945711/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6111796701/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6r : (12311179313059548391/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4934147226362668741/204800000000000000) := imul_nn (12311179313059548391/512000000000000000) (4934147226362668741/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2723945/524288) (2748823/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10689/2048) (12439/524288) (by norm_num) hx6
  have hc6r : (185818301/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5061677707/10000000000) := cos_encl2 _ (10689/2048) (isub (185818301/400000000) (5061677707/10000000000) (imul_nn (4852884501/10000000000) (4854250731/10000000000) pt114.1 hd6.1 (by norm_num)) (imul_nx (-6482093/312500000) (6482093/312500000) pt114.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8857952303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3450061/4000000) := sin_encl2 _ (10689/2048) (iadd (-8857952303/10000000000) (-3450061/4000000) (imul_py (-874278273/1000000000) (-8740322073/10000000000) pt114.2 hd6.1 (by norm_num)) (imul_px (-115169573/10000000000) (115169573/10000000000) pt114.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (185818301/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5061677707/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8857952303/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3450061/4000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1695579857/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (195389769/1000000000) := imul_nn (1695579857/10000000000) (195389769/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-683865451/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-787039531/2500000000) := imul_px (-683865451/2000000000) (-787039531/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1954969679/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3111647939/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (230952307/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2963638577/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7r : (13370348634152638109/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6698309210588718219/256000000000000000) := imul_nn (13370348634152638109/512000000000000000) (6698309210588718219/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1028797/1048576) (1082691/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1031/1024) (26947/1048576) (by norm_num) hx7
  have hc7r : (2563209419/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5562565731/10000000000) := cos_encl2 _ (1031/1024) (isub (2563209419/5000000000) (5562565731/10000000000) (imul_nn (2671804867/5000000000) (1069074967/2000000000) pt115.1 hd7.1 (by norm_num)) (imul_px (-13574431/625000000) (13574431/625000000) pt115.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (415564397/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8588816661/10000000000) := sin_encl2 _ (1031/1024) (iadd (415564397/500000000) (8588816661/10000000000) (imul_nn (8448656921/10000000000) (13205387/15625000) pt115.2 hd7.1 (by norm_num)) (imul_px (-137368981/10000000000) (137368981/10000000000) pt115.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2563209419/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5562565731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (415564397/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8588816661/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (343143887/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1978413081/10000000000) := imul_nn (343143887/2000000000) (1978413081/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2781637377/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3054746327/10000000000) := imul_nn (2781637377/10000000000) (3054746327/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1835344557/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (254503051/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4629255833/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (752298113/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (14287842832875728771/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28631830587401930063/1024000000000000000) := imul_nn (14287842832875728771/512000000000000000) (28631830587401930063/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2907909/1048576) (2965755/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (717/256) (28923/1048576) (by norm_num) hx8
  have hc8r : (-9517034747/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-233226379/250000000) := cos_encl2 _ (717/256) (isub (-9517034747/10000000000) (-233226379/250000000) (imul_py (-4712418813/5000000000) (-9421252281/10000000000) pt116.1 hd8.1 (by norm_num)) (imul_px (-92197121/10000000000) (92197121/10000000000) pt116.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (24650251/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3602485817/10000000000) := sin_encl2 _ (717/256) (iadd (24650251/80000000) (3602485817/10000000000) (imul_nn (208827989/625000000) (417814921/1250000000) pt116.2 hd8.1 (by norm_num)) (imul_nx (-259966449/10000000000) (259966449/10000000000) pt116.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9517034747/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-233226379/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (24650251/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3602485817/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3153082297/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-289633879/1000000000) := imul_px (-3153082297/10000000000) (-289633879/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (478313967/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (596768561/5000000000) := imul_nn (478313967/5000000000) (596768561/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (517606817/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (219372223/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5585883767/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3605961013/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp99 rp100 h1 h2
  have hx9r : (3774282517717684091/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30253585205354681359/1024000000000000000) := imul_nn (3774282517717684091/128000000000000000) (30253585205354681359/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2282665/524288) (2313047/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (561/128) (15191/524288) (by norm_num) hx9
  have hc9r : (-3510574411/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2960913699/10000000000) := cos_encl2 _ (561/128) (isub (-3510574411/10000000000) (-2960913699/10000000000) (imul_py (-3236423319/10000000000) (-3235064791/10000000000) pt117.1 hd9.1 (by norm_num)) (imul_nx (-68537773/2500000000) (68537773/2500000000) pt117.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2388892207/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9364049417/10000000000) := sin_encl2 _ (561/128) (iadd (-2388892207/2500000000) (-9364049417/10000000000) (imul_py (-9461794973/10000000000) (-1182227909/1250000000) pt117.2 hd9.1 (by norm_num)) (imul_nx (-18754771/2000000000) (18754771/2000000000) pt117.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-3510574411/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2960913699/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2388892207/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9364049417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1092539173/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-430164023/5000000000) := imul_px (-1092539173/10000000000) (-430164023/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-743456201/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-680208473/2500000000) := imul_px (-743456201/2500000000) (-680208473/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-143733089/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (166674273/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2612058963/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2245544067/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-156257131/2500000000) (134749771/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (2190851701/625000000) (12077693851/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-9832852557/10000000000) (-3871476207/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (4919149227/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (52915016383/10000000000) := iadd (4919149227/2000000000) (52915016383/10000000000) (iadd (8607149673/2500000000) (60657968797/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7730706651/10000000000) (17929203633/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-2105197563/10000000000) (-285693949/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (-6691105809/2500000000) (-6121876257/2500000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (17899574173/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (2924926527/625000000) := isub (17899574173/10000000000) (2924926527/625000000) (isub (-1317586171/2000000000) (5008600299/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4704919/125000000) (256063869/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-1249590873/312500000) (-7302675653/2000000000) hT hi9 (by norm_num)
  have hY := iadd (-2475657151/625000000) (-36001250527/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14690597533/10000000000) (-2886383791/2500000000) hT hr9 (by norm_num)
  have v2 := imul_nx (1190364827/10000000000) (1393980377/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-1608457791/1000000000) (-12735899991/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-905331807137/5000000000) (-1803267250061/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8387451171/10000000000) (16807861329/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (77570069483/5000000000) (197822092773/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-4998363493/10000000000) (-2282086141/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (150141775473/10000000000) (24442500829/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-459081173/2500000000) (-721595947/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (490639065029/10000000000) (538459636783/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-21611838459/400000000) (-30710041311/625000000) g3 g4 (by norm_num)
  have hPR2 : (21993286511/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (9316353651/1250000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19264783783/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (25145738819/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21993286511/5000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19264783783/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (17/32) (9/16) (13769/1024) (5221301/16777216) (21993286511/5000000000) (19264783783/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13769/1024) ≤ t) (h4 : t ≤ (3449/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13769/1024) ≤ t ∧ t ≤ (3449/256) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2r : (4771971764558531883/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1195332312877158233/128000000000000000) := imul_nn (4771971764558531883/512000000000000000) (1195332312877158233/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (398075/131072) (400517/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6239/2048) (1221/131072) (by norm_num) hx2
  have hc2r : (-9963568881/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9945425937/10000000000) := cos_encl2 _ (6239/2048) (isub (-9963568881/10000000000) (-9945425937/10000000000) (imul_py (-9954713373/10000000000) (-1990856289/2000000000) pt119.1 hd2.1 (by norm_num)) (imul_px (-2213877/2500000000) (2213877/2500000000) pt119.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (10723093/125000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (104335477/1000000000) := sin_encl2 _ (6239/2048) (iadd (10723093/125000000) (104335477/1000000000) (imul_nn (950580481/10000000000) (950621729/10000000000) pt119.2 hd2.1 (by norm_num)) (imul_nx (-92733041/10000000000) (92733041/10000000000) pt119.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9963568881/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9945425937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (10723093/125000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (104335477/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3447171099/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-841790299/1250000000) := imul_px (-3447171099/5000000000) (-841790299/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (580872177/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (180488661/2500000000) := imul_nn (580872177/10000000000) (180488661/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1552828901/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (408209701/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (580872177/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (180488661/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (7563396301329186941/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3789113783619377551/256000000000000000) := imul_nn (7563396301329186941/512000000000000000) (3789113783619377551/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2312709/1048576) (2343419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4547/2048) (15355/1048576) (by norm_num) hx3
  have hc3r : (-6163861333/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185311193/312500000) := cos_encl2 _ (4547/2048) (isub (-6163861333/10000000000) (-185311193/312500000) (imul_py (-6047233943/10000000000) (-3023292783/5000000000) pt120.1 hd3.1 (by norm_num)) (imul_px (-11662739/1000000000) (11662739/1000000000) pt120.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3937474037/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (805290939/1000000000) := sin_encl2 _ (4547/2048) (iadd (3937474037/5000000000) (805290939/1000000000) (imul_nn (995437721/1250000000) (497772231/625000000) pt120.2 hd3.1 (by norm_num)) (imul_nx (-44276847/5000000000) (44276847/5000000000) pt120.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6163861333/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-185311193/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3937474037/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (805290939/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-171930261/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-799117849/2500000000) := imul_px (-171930261/500000000) (-799117849/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4244894401/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4492439847/10000000000) := imul_nn (4244894401/10000000000) (4492439847/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-166473709/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17301553/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2412883289/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5214394491/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (9543943529123466351/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239066462575278511/12800000000000000) := imul_nn (9543943529123466351/512000000000000000) (239066462575278511/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6368915/1048576) (6407533/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12477/2048) (19309/1048576) (by norm_num) hx4
  have hc4r : (978173351/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1231659817/1250000000) := cos_encl2 _ (12477/2048) (isub (978173351/1000000000) (1231659817/1250000000) (imul_nn (1227084211/1250000000) (4909169179/5000000000) pt121.1 hd4.1 (by norm_num)) (imul_nx (-17470089/5000000000) (17470089/5000000000) pt121.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-207822747/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-858153117/5000000000) := sin_encl2 _ (12477/2048) (iadd (-207822747/1000000000) (-858153117/5000000000) (imul_py (-237178463/1250000000) (-948553/5000000) pt121.2 hd4.1 (by norm_num)) (imul_px (-90399883/5000000000) (90399883/5000000000) pt121.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (978173351/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1231659817/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-207822747/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-858153117/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4484943159/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (471776737/1000000000) := imul_nn (4484943159/10000000000) (471776737/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-995059027/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-786929627/10000000000) := imul_px (-995059027/10000000000) (-786929627/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4151995741/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2393486791/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3830707551/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (138358277/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp87 rp88 h1 h2
  have hx5r : (22160350616292276423/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (555095135998828051/25600000000000000) := imul_nn (22160350616292276423/1024000000000000000) (555095135998828051/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2926731/1048576) (2971509/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (45/16) (22389/1048576) (by norm_num) hx5
  have hc5r : (-953236549/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2348049201/2500000000) := cos_encl2 _ (45/16) (isub (-953236549/1000000000) (-2348049201/2500000000) (imul_py (-4731679867/5000000000) (-14783129/15625000) pt122.1 hd5.1 (by norm_num)) (imul_px (-17251439/2500000000) (17251439/2500000000) pt122.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (3029048469/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343390497/1000000000) := sin_encl2 _ (45/16) (iadd (3029048469/10000000000) (343390497/1000000000) (imul_nn (3231108369/10000000000) (323184507/1000000000) pt122.2 hd5.1 (by norm_num)) (imul_nx (-2020599/100000000) (2020599/100000000) pt122.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-953236549/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2348049201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (3029048469/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (343390497/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2026949863/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-949590543/2500000000) := imul_px (-2026949863/5000000000) (-949590543/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1224998087/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1460362219/10000000000) := imul_nn (1224998087/10000000000) (1460362219/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (19619203/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (98861141/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2527852819/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5887827083/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp90 rp91 h1 h2
  have hx6r : (24670736131788229049/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1235955681874126261/51200000000000000) := imul_nn (24670736131788229049/1024000000000000000) (1235955681874126261/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5497639/1048576) (5547225/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5393/1024) (24793/1048576) (by norm_num) hx6
  have hc6r : (50602157/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5463791409/10000000000) := cos_encl2 _ (5393/1024) (isub (50602157/100000000) (5463791409/10000000000) (imul_nn (5261268007/10000000000) (2631369551/5000000000) pt123.1 hd6.1 (by norm_num)) (imul_nx (-201052307/10000000000) (201052307/10000000000) pt123.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2156896393/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8376339569/10000000000) := sin_encl2 _ (5393/1024) (iadd (-2156896393/2500000000) (-8376339569/10000000000) (imul_py (-4251575507/5000000000) (-8500774127/10000000000) pt123.2 hd6.1 (by norm_num)) (imul_px (-62217279/5000000000) (62217279/5000000000) pt123.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (50602157/100000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5463791409/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2156896393/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8376339569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1846965507/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (65910023/312500000) := imul_nn (1846965507/10000000000) (65910023/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-3330401597/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1528671027/5000000000) := imul_px (-3330401597/10000000000) (-1528671027/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (972530761/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1548866073/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1725304041/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2830485029/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp93 rp94 h1 h2
  have hx7r : (26793236842329744451/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1677861026023711899/64000000000000000) := imul_nn (26793236842329744451/1024000000000000000) (1677861026023711899/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (270629/262144) (284123/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2167/2048) (6747/262144) (by norm_num) hx7
  have hc7r : (2339664193/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1282381271/2500000000) := cos_encl2 _ (2167/2048) (isub (2339664193/5000000000) (1282381271/2500000000) (imul_nn (4903614387/10000000000) (4905239083/10000000000) pt124.1 hd7.1 (by norm_num)) (imul_px (-224286001/10000000000) (224286001/10000000000) pt124.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (171702823/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8840527219/10000000000) := sin_encl2 _ (2167/2048) (iadd (171702823/200000000) (8840527219/10000000000) (imul_nn (8711391029/10000000000) (435713867/500000000) pt124.2 hd7.1 (by norm_num)) (imul_px (-126249879/10000000000) (126249879/10000000000) pt124.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2339664193/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1282381271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (171702823/200000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8840527219/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1566086367/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (364879087/2000000000) := imul_nn (1566086367/10000000000) (364879087/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2873291081/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (628854221/2000000000) := imul_nn (2873291081/10000000000) (628854221/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3511147889/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4922127581/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2299297561/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2987378067/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp96 rp97 h1 h2
  have hx8r : (28631830587376787869/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7171993877256827423/256000000000000000) := imul_nn (28631830587376787869/1024000000000000000) (7171993877256827423/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1482701/524288) (1511475/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (731/256) (14387/524288) (by norm_num) hx8
  have hc8r : (-1934179787/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4756195069/5000000000) := cos_encl2 _ (731/256) (isub (-1934179787/2000000000) (-4756195069/5000000000) (imul_py (-299795329/312500000) (-1917967709/2000000000) pt125.1 hd8.1 (by norm_num)) (imul_px (-77448407/10000000000) (77448407/10000000000) pt125.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (127902083/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3085612521/10000000000) := sin_encl2 _ (731/256) (iadd (127902083/500000000) (3085612521/10000000000) (imul_nn (1410647887/5000000000) (2822358407/10000000000) pt125.2 hd8.1 (by norm_num)) (imul_nx (-131627057/5000000000) (131627057/5000000000) pt125.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1934179787/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4756195069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (127902083/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3085612521/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-400507367/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-18457861/62500000) := imul_px (-400507367/1250000000) (-18457861/62500000) hp8 hc8 (by norm_num)
  have hi8 : (794180671/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (511146091/5000000000) := imul_nn (794180671/10000000000) (511146091/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (307088953/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1968869821/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5392775793/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1749262079/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp99 rp100 h1 h2
  have hx9r : (7563396301332381349/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7578227567235695839/256000000000000000) := imul_nn (7563396301332381349/256000000000000000) (7578227567235695839/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4626079/1048576) (4687201/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9095/2048) (30561/1048576) (by norm_num) hx9
  have hc9r : (-2962267347/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2399571079/10000000000) := cos_encl2 _ (9095/2048) (isub (-2962267347/10000000000) (-2399571079/10000000000) (imul_py (-1340744329/5000000000) (-335043721/1250000000) pt126.1 hd9.1 (by norm_num)) (imul_nx (-280778689/10000000000) (280778689/10000000000) pt126.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9711927521/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2387882643/2500000000) := sin_encl2 _ (9095/2048) (iadd (-9711927521/10000000000) (-2387882643/2500000000) (imul_py (-1204221861/1250000000) (-1925936641/2000000000) pt126.2 hd9.1 (by norm_num)) (imul_nx (-78152633/10000000000) (78152633/10000000000) pt126.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2962267347/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2399571079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9711927521/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2387882643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-921898453/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-348611697/5000000000) := imul_px (-921898453/10000000000) (-348611697/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1511242893/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2775308731/10000000000) := imul_px (-1511242893/5000000000) (-2775308731/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-1229619/20000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1271646427/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2370290007/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (844347917/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp102 rp103 h1 h2
  have hx10r : (3170429414542213159/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3970807992869770581/128000000000000000) := imul_nn (3170429414542213159/102400000000000000) (3970807992869770581/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6111605/1048576) (6175371/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (11999/2048) (31883/1048576) (by norm_num) hx10
  have hc10r : (4491944253/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (369538123/400000000) := cos_encl2 _ (11999/2048) (isub (4491944253/5000000000) (369538123/400000000) (imul_nn (9109064427/10000000000) (4556638577/5000000000) pt127.1 hd10.1 (by norm_num)) (imul_nx (-125175921/10000000000) (125175921/10000000000) pt127.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4393914963/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959453833/2500000000) := sin_encl2 _ (11999/2048) (iadd (-4393914963/10000000000) (-959453833/2500000000) (imul_py (-4116816673/10000000000) (-2057456811/5000000000) pt127.2 hd10.1 (by norm_num)) (imul_px (-27709829/1000000000) (27709829/1000000000) pt127.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4491944253/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (369538123/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4393914963/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-959453833/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (307520523/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (84957057/312500000) := imul_nn (307520523/1250000000) (84957057/312500000) hp10 hc10 (by norm_num)
  have hi10 : (-258601967/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-262738563/2500000000) := imul_px (-258601967/2000000000) (-262738563/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (461338671/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3990272251/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (269320043/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3170785333/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-935220059/5000000000) (-403671337/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (7242710297/5000000000) (8543780167/2000000000) hT hI10 (by norm_num)
  have e3 := icmul (307520523/125000000) (84957057/31250000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (9304155579/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (69097816401/10000000000) := iadd (9304155579/2500000000) (69097816401/10000000000) (iadd (3153745119/2500000000) (41911558161/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24813172503/10000000000) (26879783191/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-2378089/16000000) (-18852403/400000000) hM hI10 (by norm_num)
  have f3 := icmul (-258601967/200000000) (-262738563/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (17897012549/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (68175970357/10000000000) := isub (17897012549/5000000000) (68175970357/10000000000) (isub (12642241289/5000000000) (55245872007/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-254871171/2000000000) (-107632183/1000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-3484055407/2000000000) (-14131434663/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-1869463289/1000000000) (-15207756493/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (33080078759/10000000000) (45783889/12500000) hT hr10 (by norm_num)
  have v2 := imul_nx (91958497/2000000000) (606098361/10000000000) hM hi10 (by norm_num)
  have hYI := isub (16236990199/5000000000) (7233463743/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1817761383057/10000000000) (-1810351114273/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1050491333/1250000000) (16840820313/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-98836260757/2000000000) (-445376097179/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-217753463/1000000000) (-441607333/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-99271767683/2000000000) (-89251862369/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1033752461/5000000000) (4578388901/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (38051924023/2000000000) (117519167299/5000000000) hw hi10 (by norm_num)
  have hZI := isub (-58242707419/2500000000) (-92840615607/5000000000) g3 g4 (by norm_num)
  have hPR2 : (10171044227/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (2335197039/312500000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15768942159/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (10078327313/2000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10171044227/2500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (15768942159/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (17/32) (9/16) (3449/256) (4937079/16777216) (10171044227/2500000000) (15768942159/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_H_c7
end EM

#print axioms EM.RB2_H_c7.tile0
#print axioms EM.RB2_H_c7.tile1
#print axioms EM.RB2_H_c7.tile2
#print axioms EM.RB2_H_c7.tile3
#print axioms EM.RB2_H_c7.tile4
#print axioms EM.RB2_H_c7.tile5
#print axioms EM.RB2_H_c7.tile6
#print axioms EM.RB2_H_c7.tile7
#print axioms EM.RB2_H_c7.tile8
#print axioms EM.RB2_H_c7.tile9
