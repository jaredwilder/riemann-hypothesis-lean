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
namespace RB2_H_c70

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

theorem pt0 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 142 256 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (11452975/16777216) :=
  rpow_hi 2 (by norm_num) (141/256) 141 256 (11452975/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2362665793/2500000000) ≤ Real.cos (719/256) ∧ Real.cos (719/256) ≤ (-9450663171/10000000000)) ∧ ((3268786567/10000000000) ≤ Real.sin (719/256) ∧ Real.sin (719/256) ≤ (408598321/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 142 256 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2290185/4194304) :=
  rpow_hi 3 (by norm_num) (141/256) 141 256 (2290185/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((266126381/312500000) ≤ Real.cos (565/1024) ∧ Real.cos (565/1024) ≤ (8516044193/10000000000)) ∧ ((1310462497/2500000000) ≤ Real.sin (565/1024) ∧ Real.sin (565/1024) ≤ (5241849989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 142 256 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3909189/8388608) :=
  rpow_hi 4 (by norm_num) (141/256) 141 256 (3909189/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-8611788323/10000000000) ≤ Real.cos (3763/1024) ∧ Real.cos (3763/1024) ≤ (-4305894161/5000000000)) ∧ ((-2541510471/5000000000) ≤ Real.sin (3763/1024) ∧ Real.sin (3763/1024) ≤ (-5083020941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 142 256 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6914177/16777216) :=
  rpow_hi 5 (by norm_num) (141/256) 141 256 (6914177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((199673921/200000000) ≤ Real.cos (12751/2048) ∧ Real.cos (12751/2048) ≤ (9983696051/10000000000)) ∧ ((-71350059/1250000000) ≤ Real.sin (12751/2048) ∧ Real.sin (12751/2048) ≤ (-570800471/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 142 256 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (6253583/16777216) :=
  rpow_hi 6 (by norm_num) (141/256) 141 256 (6253583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-5053518047/10000000000) ≤ Real.cos (2151/1024) ∧ Real.cos (2151/1024) ≤ (-2526759023/5000000000)) ∧ ((4314567051/5000000000) ≤ Real.sin (2151/1024) ∧ Real.sin (2151/1024) ≤ (8629134103/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 142 256 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (5744549/16777216) :=
  rpow_hi 7 (by norm_num) (141/256) 141 256 (5744549/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 142 256 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1334305/4194304) :=
  rpow_hi 8 (by norm_num) (141/256) 141 256 (1334305/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7866022753/10000000000) ≤ Real.cos (11505/2048) ∧ Real.cos (11505/2048) ≤ (3933011377/5000000000)) ∧ ((-771825009/1250000000) ≤ Real.sin (11505/2048) ∧ Real.sin (11505/2048) ≤ (-6174600071/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 142 256 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1250493/4194304) :=
  rpow_hi 9 (by norm_num) (141/256) 141 256 (1250493/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((6901630153/10000000000) ≤ Real.cos (1657/2048) ∧ Real.cos (1657/2048) ≤ (3450815077/5000000000)) ∧ ((452283707/625000000) ≤ Real.sin (1657/2048) ∧ Real.sin (1657/2048) ≤ (7236539313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 142 256 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2359983/8388608) :=
  rpow_hi 10 (by norm_num) (141/256) 141 256 (2359983/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-541131289/1000000000) ≤ Real.cos (1097/512) ∧ Real.cos (1097/512) ≤ (-5411312889/10000000000)) ∧ ((4204690619/5000000000) ≤ Real.sin (1097/512) ∧ Real.sin (1097/512) ≤ (8409381239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 142 256 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2239291/8388608) :=
  rpow_hi 11 (by norm_num) (141/256) 141 256 (2239291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4880837703/5000000000) ≤ Real.cos (3441/1024) ∧ Real.cos (3441/1024) ≤ (-1952335081/2000000000)) ∧ ((-2170182777/10000000000) ≤ Real.sin (3441/1024) ∧ Real.sin (3441/1024) ≤ (-271272847/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 142 256 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1067253/4194304) :=
  rpow_hi 12 (by norm_num) (141/256) 141 256 (1067253/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2298467659/10000000000) ≤ Real.cos (1147/256) ∧ Real.cos (1147/256) ≤ (-1149233829/5000000000)) ∧ ((-9732268309/10000000000) ≤ Real.sin (1147/256) ∧ Real.sin (1147/256) ≤ (-2433067077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 142 256 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (127653/524288) :=
  rpow_hi 13 (by norm_num) (141/256) 141 256 (127653/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((721300009/1000000000) ≤ Real.cos (11301/2048) ∧ Real.cos (11301/2048) ≤ (7213000091/10000000000)) ∧ ((-1731556917/2500000000) ≤ Real.sin (11301/2048) ∧ Real.sin (11301/2048) ≤ (-6926227667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 142 256 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3921519/16777216) :=
  rpow_hi 14 (by norm_num) (141/256) 141 256 (3921519/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1960055513/2000000000) ≤ Real.cos (205/1024) ∧ Real.cos (205/1024) ≤ (4900138783/5000000000)) ∧ ((994303731/5000000000) ≤ Real.sin (205/1024) ∧ Real.sin (205/1024) ≤ (1988607463/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 142 256 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3775297/16777216) :=
  rpow_hi 15 (by norm_num) (141/256) 141 256 (3775297/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2252300869/5000000000) ≤ Real.cos (565/512) ∧ Real.cos (565/512) ≤ (4504601739/10000000000)) ∧ ((8927965231/10000000000) ≤ Real.sin (565/512) ∧ Real.sin (565/512) ≤ (557997827/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 142 256 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (56929/262144) :=
  rpow_hi 16 (by norm_num) (141/256) 141 256 (56929/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-929306347/2500000000) ≤ Real.cos (3997/2048) ∧ Real.cos (3997/2048) ≤ (-3717225387/10000000000)) ∧ ((9283438771/10000000000) ≤ Real.sin (3997/2048) ∧ Real.sin (3997/2048) ≤ (2320859693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 142 256 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1761903/8388608) :=
  rpow_hi 17 (by norm_num) (141/256) 141 256 (1761903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9250460469/10000000000) ≤ Real.cos (1409/512) ∧ Real.cos (1409/512) ≤ (-2312615117/2500000000)) ∧ ((3798549871/10000000000) ≤ Real.sin (1409/512) ∧ Real.sin (1409/512) ≤ (237409367/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 142 256 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3414599/16777216) :=
  rpow_hi 18 (by norm_num) (141/256) 141 256 (3414599/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4667563419/5000000000) ≤ Real.cos (7185/2048) ∧ Real.cos (7185/2048) ≤ (-9335126837/10000000000)) ∧ ((-3585443757/10000000000) ≤ Real.sin (7185/2048) ∧ Real.sin (7185/2048) ≤ (-896360939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 142 256 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1657207/8388608) :=
  rpow_hi 19 (by norm_num) (141/256) 141 256 (1657207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4669393667/10000000000) ≤ Real.cos (541/128) ∧ Real.cos (541/128) ≤ (-2334696833/5000000000)) ∧ ((-176857867/200000000) ≤ Real.sin (541/128) ∧ Real.sin (541/128) ≤ (-8842893349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (71/128) 142 256 (3184597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3222087/16777216) :=
  rpow_hi 20 (by norm_num) (141/256) 141 256 (3222087/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1955229923/10000000000) ≤ Real.cos (5027/1024) ∧ Real.cos (5027/1024) ≤ (488807481/2500000000)) ∧ ((-9806991177/10000000000) ≤ Real.sin (5027/1024) ∧ Real.sin (5027/1024) ≤ (-1225873897/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (71/128) 142 256 (3099567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1568327/8388608) :=
  rpow_hi 21 (by norm_num) (141/256) 141 256 (1568327/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((3748701753/5000000000) ≤ Real.cos (11387/2048) ∧ Real.cos (11387/2048) ≤ (7497403507/10000000000)) ∧ ((-6617321261/10000000000) ≤ Real.sin (11387/2048) ∧ Real.sin (11387/2048) ≤ (-330866063/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (71/128) 142 256 (3020609/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((22:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (3057307/16777216) :=
  rpow_hi 22 (by norm_num) (141/256) 141 256 (3057307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((9948981459/10000000000) ≤ Real.cos (12661/2048) ∧ Real.cos (12661/2048) ≤ (497449073/500000000)) ∧ ((-1008844841/10000000000) ≤ Real.sin (12661/2048) ∧ Real.sin (12661/2048) ≤ (-25221121/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (71/128) 142 256 (2947041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((23:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2983363/16777216) :=
  rpow_hi 23 (by norm_num) (141/256) 141 256 (2983363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((1760289861/2000000000) ≤ Real.cos (1013/2048) ∧ Real.cos (1013/2048) ≤ (4400724653/5000000000)) ∧ ((1186762669/2500000000) ≤ Real.sin (1013/2048) ∧ Real.sin (1013/2048) ≤ (4747050677/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (71/128) 142 256 (719571/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((24:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2914243/16777216) :=
  rpow_hi 24 (by norm_num) (141/256) 141 256 (2914243/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((1209252447/2500000000) ≤ Real.cos (2183/2048) ∧ Real.cos (2183/2048) ≤ (4837009789/10000000000)) ∧ ((1094041649/1250000000) ≤ Real.sin (2183/2048) ∧ Real.sin (2183/2048) ≤ (8752333193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (71/128) 142 256 (1406921/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((25:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2849451/16777216) :=
  rpow_hi 25 (by norm_num) (141/256) 141 256 (2849451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-109839049/2500000000) ≤ Real.cos (3307/2048) ∧ Real.cos (3307/2048) ≤ (-87871239/2000000000)) ∧ ((2497585911/2500000000) ≤ Real.sin (3307/2048) ∧ Real.sin (3307/2048) ≤ (1998068729/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (71/128) 142 256 (2753287/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((26:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2788557/16777216) :=
  rpow_hi 26 (by norm_num) (141/256) 141 256 (2788557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-1353854597/2500000000) ≤ Real.cos (4389/2048) ∧ Real.cos (4389/2048) ≤ (-5415418387/10000000000)) ∧ ((8406737993/10000000000) ≤ Real.sin (4389/2048) ∧ Real.sin (4389/2048) ≤ (4203368997/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (337031/2097152) ≤ (((27:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (71/128) 142 256 (337031/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((27:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1365595/8388608) :=
  rpow_hi 27 (by norm_num) (141/256) 141 256 (1365595/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-4412282579/5000000000) ≤ Real.cos (5431/2048) ∧ Real.cos (5431/2048) ≤ (-8824565157/10000000000)) ∧ ((2351969907/5000000000) ≤ Real.sin (5431/2048) ∧ Real.sin (5431/2048) ≤ (940787963/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2642403/16777216) ≤ (((28:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (71/128) 142 256 (2642403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((28:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2677027/16777216) :=
  rpow_hi 28 (by norm_num) (141/256) 141 256 (2677027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-9999989141/10000000000) ≤ Real.cos (6437/2048) ∧ Real.cos (6437/2048) ≤ (-499999457/500000000)) ∧ ((-7368761/5000000000) ≤ Real.sin (6437/2048) ∧ Real.sin (6437/2048) ≤ (-14737521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1295733/8388608) ≤ (((29:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (71/128) 142 256 (1295733/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((29:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2625783/16777216) :=
  rpow_hi 29 (by norm_num) (141/256) 141 256 (2625783/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-4443984221/5000000000) ≤ Real.cos (7409/2048) ∧ Real.cos (7409/2048) ≤ (-8887968441/10000000000)) ∧ ((-4583013963/10000000000) ≤ Real.sin (7409/2048) ∧ Real.sin (7409/2048) ≤ (-2291506981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1271595/8388608) ≤ (((30:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (71/128) 142 256 (1271595/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((30:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2577209/16777216) :=
  rpow_hi 30 (by norm_num) (141/256) 141 256 (2577209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-47501129/80000000) ≤ Real.cos (8349/2048) ∧ Real.cos (8349/2048) ≤ (-1484410281/2500000000)) ∧ ((-8046391607/10000000000) ≤ Real.sin (8349/2048) ∧ Real.sin (8349/2048) ≤ (-4023195803/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (312169/2097152) ≤ (((31:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (71/128) 142 256 (312169/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((31:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1265541/8388608) :=
  rpow_hi 31 (by norm_num) (141/256) 141 256 (1265541/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-47556633/250000000) ≤ Real.cos (9259/2048) ∧ Real.cos (9259/2048) ≤ (-1902265319/10000000000)) ∧ ((-2454350559/2500000000) ≤ Real.sin (9259/2048) ∧ Real.sin (9259/2048) ≤ (-1963480447/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (2453757/16777216) ≤ (((32:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (71/128) 142 256 (2453757/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((32:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2487207/16777216) :=
  rpow_hi 32 (by norm_num) (141/256) 141 256 (2487207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-9615158259/10000000000) ≤ Real.cos (1751/512) ∧ Real.cos (1751/512) ≤ (-4807579129/5000000000)) ∧ ((-343436941/1250000000) ≤ Real.sin (1751/512) ∧ Real.sin (1751/512) ≤ (-2747495527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((-4731679867/5000000000) ≤ Real.cos (45/16) ∧ Real.cos (45/16) ≤ (-9463359733/10000000000)) ∧ ((3231845069/10000000000) ≤ Real.sin (45/16) ∧ Real.sin (45/16) ≤ (323184507/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((4246463281/5000000000) ≤ Real.cos (1139/2048) ∧ Real.cos (1139/2048) ≤ (8492926563/10000000000)) ∧ ((211168931/400000000) ≤ Real.sin (1139/2048) ∧ Real.sin (1139/2048) ≤ (1319805819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-8586866323/10000000000) ≤ Real.cos (471/128) ∧ Real.cos (471/128) ≤ (-4293433161/5000000000)) ∧ ((-5125009929/10000000000) ≤ Real.sin (471/128) ∧ Real.sin (471/128) ≤ (-640626241/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((9986869183/10000000000) ≤ Real.cos (12763/2048) ∧ Real.cos (12763/2048) ≤ (156044831/156250000)) ∧ ((-51229279/1000000000) ≤ Real.sin (12763/2048) ∧ Real.sin (12763/2048) ≤ (-512292789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-2554095323/5000000000) ≤ Real.cos (4315/2048) ∧ Real.cos (4315/2048) ≤ (-1021638129/2000000000)) ∧ ((8596882477/10000000000) ≤ Real.sin (4315/2048) ∧ Real.sin (4315/2048) ≤ (4298441239/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-839452383/1250000000) ≤ Real.cos (8143/2048) ∧ Real.cos (8143/2048) ≤ (-6715619063/10000000000)) ∧ ((-7409484503/10000000000) ≤ Real.sin (8143/2048) ∧ Real.sin (8143/2048) ≤ (-3704742251/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((247219859/312500000) ≤ Real.cos (45/8) ∧ Real.cos (45/8) ≤ (7911035489/10000000000)) ∧ ((-2446729/4000000) ≤ Real.sin (45/8) ∧ Real.sin (45/8) ≤ (-6116822499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((1369688703/2000000000) ≤ Real.cos (209/256) ∧ Real.cos (209/256) ≤ (1712110879/2500000000)) ∧ ((7286893811/10000000000) ≤ Real.sin (209/256) ∧ Real.sin (209/256) ≤ (1821723453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-342558131/625000000) ≤ Real.cos (4405/2048) ∧ Real.cos (4405/2048) ≤ (-1096186019/2000000000)) ∧ ((1672834783/2000000000) ≤ Real.sin (4405/2048) ∧ Real.sin (4405/2048) ≤ (2091043479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-4871662549/5000000000) ≤ Real.cos (6899/2048) ∧ Real.cos (6899/2048) ≤ (-9743325097/10000000000)) ∧ ((-2251136613/10000000000) ≤ Real.sin (6899/2048) ∧ Real.sin (6899/2048) ≤ (-562784153/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-2212842471/10000000000) ≤ Real.cos (4597/1024) ∧ Real.cos (4597/1024) ≤ (-221284247/1000000000)) ∧ ((-975209353/1000000000) ≤ Real.sin (4597/1024) ∧ Real.sin (4597/1024) ≤ (-9752093529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((7270244033/10000000000) ≤ Real.cos (5659/1024) ∧ Real.cos (5659/1024) ≤ (3635122017/5000000000)) ∧ ((-3433058101/5000000000) ≤ Real.sin (5659/1024) ∧ Real.sin (5659/1024) ≤ (-6866116201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((9782421273/10000000000) ≤ Real.cos (107/512) ∧ Real.cos (107/512) ≤ (4891210637/5000000000)) ∧ ((1037332399/5000000000) ≤ Real.sin (107/512) ∧ Real.sin (107/512) ≤ (2074664799/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((552697659/1250000000) ≤ Real.cos (2279/2048) ∧ Real.cos (2279/2048) ≤ (4421581273/10000000000)) ∧ ((4484685581/5000000000) ≤ Real.sin (2279/2048) ∧ Real.sin (2279/2048) ≤ (8969371163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-3807705279/10000000000) ≤ Real.cos (4017/2048) ∧ Real.cos (4017/2048) ≤ (-1903852639/5000000000)) ∧ ((9246695653/10000000000) ≤ Real.sin (4017/2048) ∧ Real.sin (4017/2048) ≤ (4623347827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-9285302329/10000000000) ≤ Real.cos (5655/2048) ∧ Real.cos (5655/2048) ≤ (-1160662791/1250000000)) ∧ ((3712567933/10000000000) ≤ Real.sin (5655/2048) ∧ Real.sin (5655/2048) ≤ (1856283967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-4582816007/10000000000) ≤ Real.cos (2169/512) ∧ Real.cos (2169/512) ≤ (-2291408003/5000000000)) ∧ ((-4444035257/5000000000) ≤ Real.sin (2169/512) ∧ Real.sin (2169/512) ≤ (-8888070513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((256363321/1250000000) ≤ Real.cos (5037/1024) ∧ Real.cos (5037/1024) ≤ (2050906569/10000000000)) ∧ ((-9787429809/10000000000) ≤ Real.sin (5037/1024) ∧ Real.sin (5037/1024) ≤ (-611714363/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((1891215391/2500000000) ≤ Real.cos (713/128) ∧ Real.cos (713/128) ≤ (1512972313/2000000000)) ∧ ((-6540097057/10000000000) ≤ Real.sin (713/128) ∧ Real.sin (713/128) ≤ (-204378033/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((2489811107/2500000000) ≤ Real.cos (12683/2048) ∧ Real.cos (12683/2048) ≤ (9959244429/10000000000)) ∧ ((-180382973/2000000000) ≤ Real.sin (12683/2048) ∧ Real.sin (12683/2048) ≤ (-56369679/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((4374974381/5000000000) ≤ Real.cos (1035/2048) ∧ Real.cos (1035/2048) ≤ (8749948763/10000000000)) ∧ ((4841321787/10000000000) ≤ Real.sin (1035/2048) ∧ Real.sin (1035/2048) ≤ (1210330447/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((148209791/312500000) ≤ Real.cos (2205/2048) ∧ Real.cos (2205/2048) ≤ (4742713313/10000000000)) ∧ ((4401893639/5000000000) ≤ Real.sin (2205/2048) ∧ Real.sin (2205/2048) ≤ (8803787279/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-546646927/10000000000) ≤ Real.cos (3329/2048) ∧ Real.cos (3329/2048) ≤ (-273323463/5000000000)) ∧ ((4992523839/5000000000) ≤ Real.sin (3329/2048) ∧ Real.sin (3329/2048) ≤ (9985047679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-1101082191/2000000000) ≤ Real.cos (4411/2048) ∧ Real.cos (4411/2048) ≤ (-2752705477/5000000000)) ∧ ((834808063/1000000000) ≤ Real.sin (4411/2048) ∧ Real.sin (4411/2048) ≤ (8348080631/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-887683501/1000000000) ≤ Real.cos (2727/1024) ∧ Real.cos (2727/1024) ≤ (-8876835009/10000000000)) ∧ ((4604541259/10000000000) ≤ Real.sin (2727/1024) ∧ Real.sin (2727/1024) ≤ (230227063/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-399967721/400000000) ≤ Real.cos (1615/512) ∧ Real.cos (1615/512) ≤ (-156237391/156250000)) ∧ ((-127038797/10000000000) ≤ Real.sin (1615/512) ∧ Real.sin (1615/512) ≤ (-31759699/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-2208984911/2500000000) ≤ Real.cos (929/256) ∧ Real.cos (929/256) ≤ (-8835939643/10000000000)) ∧ ((-4682538907/10000000000) ≤ Real.sin (929/256) ∧ Real.sin (929/256) ≤ (-2341269453/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-5846903841/10000000000) ≤ Real.cos (2093/512) ∧ Real.cos (2093/512) ≤ (-36543149/62500000)) ∧ ((-2028141321/2500000000) ≤ Real.sin (2093/512) ∧ Real.sin (2093/512) ≤ (-8112565283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-1791893649/10000000000) ≤ Real.cos (4641/1024) ∧ Real.cos (4641/1024) ≤ (-111993353/625000000)) ∧ ((-9838146023/10000000000) ≤ Real.sin (4641/1024) ∧ Real.sin (4641/1024) ≤ (-4919073011/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((1239449889/5000000000) ≤ Real.cos (2541/512) ∧ Real.cos (2541/512) ≤ (2478899779/10000000000)) ∧ ((-968788191/1000000000) ≤ Real.sin (2541/512) ∧ Real.sin (2541/512) ≤ (-9687881909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (1206115/8388608) ≤ (((33:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (71/128) 142 256 (1206115/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((33:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (76419/524288) :=
  rpow_hi 33 (by norm_num) (141/256) 141 256 (76419/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((96841613/156250000) ≤ Real.cos (2755/512) ∧ Real.cos (2755/512) ≤ (6197863233/10000000000)) ∧ ((-7847706121/10000000000) ≤ Real.sin (2755/512) ∧ Real.sin (2755/512) ≤ (-196192653/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (2372615/16777216) ≤ (((34:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 34 (by norm_num) (71/128) 142 256 (2372615/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((34:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (300691/2097152) :=
  rpow_hi 34 (by norm_num) (141/256) 141 256 (300691/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((8792245827/10000000000) ≤ Real.cos (11851/2048) ∧ Real.cos (11851/2048) ≤ (2198061457/2500000000)) ∧ ((-952815057/2000000000) ≤ Real.sin (11851/2048) ∧ Real.sin (11851/2048) ≤ (-1191018821/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (1167385/8388608) ≤ (((35:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 35 (by norm_num) (71/128) 142 256 (1167385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((35:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (2367427/16777216) :=
  rpow_hi 35 (by norm_num) (141/256) 141 256 (2367427/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((1989598303/2000000000) ≤ Real.cos (12659/2048) ∧ Real.cos (12659/2048) ≤ (2486997879/2500000000)) ∧ ((-1018560161/10000000000) ≤ Real.sin (12659/2048) ∧ Real.sin (12659/2048) ≤ (-6366001/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (2298571/16777216) ≤ (((36:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 36 (by norm_num) (71/128) 142 256 (2298571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((36:ℕ)):ℝ)^(-((141/256):ℝ)) ≤ (1165489/8388608) :=
  rpow_hi 36 (by norm_num) (141/256) 141 256 (1165489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-4816857581/5000000000) ≤ Real.cos (3495/1024) ∧ Real.cos (3495/1024) ≤ (-9633715161/10000000000)) ∧ ((-335212903/1250000000) ≤ Real.sin (3495/1024) ∧ Real.sin (3495/1024) ≤ (-2681703223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 2 (by norm_num) (143/256) 143 256 (11391117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 142 256 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((-9428097311/10000000000) ≤ Real.cos (2869/1024) ∧ Real.cos (2869/1024) ≤ (-942809731/1000000000)) ∧ ((416664229/1250000000) ≤ Real.sin (2869/1024) ∧ Real.sin (2869/1024) ≤ (3333313833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 3 (by norm_num) (143/256) 143 256 (4541223/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 142 256 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((8564307457/10000000000) ≤ Real.cos (1111/2048) ∧ Real.cos (1111/2048) ≤ (4282153729/5000000000)) ∧ ((5162619273/10000000000) ≤ Real.sin (1111/2048) ∧ Real.sin (1111/2048) ≤ (2581309637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 4 (by norm_num) (143/256) 143 256 (3867077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 142 256 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 5 (by norm_num) (143/256) 143 256 (6827779/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 142 256 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((9976321617/10000000000) ≤ Real.cos (12727/2048) ∧ Real.cos (12727/2048) ≤ (4988160809/5000000000)) ∧ ((-687755039/10000000000) ≤ Real.sin (12727/2048) ∧ Real.sin (12727/2048) ≤ (-343877519/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 6 (by norm_num) (143/256) 143 256 (3083325/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 142 256 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-2469659591/5000000000) ≤ Real.cos (4275/2048) ∧ Real.cos (4275/2048) ≤ (-4939319181/10000000000)) ∧ ((8695005809/10000000000) ≤ Real.sin (4275/2048) ∧ Real.sin (4275/2048) ≤ (869500581/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 7 (by norm_num) (143/256) 143 256 (5657873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 142 256 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((-6866148587/10000000000) ≤ Real.cos (8101/2048) ∧ Real.cos (8101/2048) ≤ (-3433074293/5000000000)) ∧ ((-7270213449/10000000000) ≤ Real.sin (8101/2048) ∧ Real.sin (8101/2048) ≤ (-908776681/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 8 (by norm_num) (143/256) 143 256 (5251209/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 142 256 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((7774733827/10000000000) ≤ Real.cos (11475/2048) ∧ Real.cos (11475/2048) ≤ (1943683457/2500000000)) ∧ ((-6289158443/10000000000) ≤ Real.sin (11475/2048) ∧ Real.sin (11475/2048) ≤ (-3144579221/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 9 (by norm_num) (143/256) 143 256 (4916837/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 142 256 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((3505186397/5000000000) ≤ Real.cos (813/1024) ∧ Real.cos (813/1024) ≤ (1402074559/2000000000)) ∧ ((891405783/1250000000) ≤ Real.sin (813/1024) ∧ Real.sin (813/1024) ≤ (1426249253/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 10 (by norm_num) (143/256) 143 256 (4635813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 142 256 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((-1319815277/2500000000) ≤ Real.cos (1089/512) ∧ Real.cos (1089/512) ≤ (-5279261107/10000000000)) ∧ ((4246451523/5000000000) ≤ Real.sin (1089/512) ∧ Real.sin (1089/512) ≤ (8492903047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 11 (by norm_num) (143/256) 143 256 (4395459/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 142 256 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((-1959075087/2000000000) ≤ Real.cos (6849/2048) ∧ Real.cos (6849/2048) ≤ (-4897687717/5000000000)) ∧ ((-1006307619/5000000000) ≤ Real.sin (6849/2048) ∧ Real.sin (6849/2048) ≤ (-2012615237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp167 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 12 (by norm_num) (143/256) 143 256 (2093465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 142 256 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt169 : ((-2459714363/10000000000) ≤ Real.cos (4571/1024) ∧ Real.cos (4571/1024) ≤ (-1229857181/5000000000)) ∧ ((-9692770773/10000000000) ≤ Real.sin (4571/1024) ∧ Real.sin (4571/1024) ≤ (-2423192693/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp170 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 13 (by norm_num) (143/256) 143 256 (2001925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 142 256 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt172 : ((7090141919/10000000000) ≤ Real.cos (11265/2048) ∧ Real.cos (11265/2048) ≤ (44313387/62500000)) ∧ ((-3525971057/5000000000) ≤ Real.sin (11265/2048) ∧ Real.sin (11265/2048) ≤ (-7051942113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 14 (by norm_num) (143/256) 143 256 (1920745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 142 256 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((9834603263/10000000000) ≤ Real.cos (373/2048) ∧ Real.cos (373/2048) ≤ (38416419/39062500)) ∧ ((1811236771/10000000000) ≤ Real.sin (373/2048) ∧ Real.sin (373/2048) ≤ (452809193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 15 (by norm_num) (143/256) 143 256 (3696259/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 142 256 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((2334736223/5000000000) ≤ Real.cos (1111/1024) ∧ Real.cos (1111/1024) ≤ (4669472447/10000000000)) ∧ ((8842851749/10000000000) ≤ Real.sin (1111/1024) ∧ Real.sin (1111/1024) ≤ (35371407/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 16 (by norm_num) (143/256) 143 256 (3565379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 142 256 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((-886086027/2500000000) ≤ Real.cos (3959/2048) ∧ Real.cos (3959/2048) ≤ (-3544344107/10000000000)) ∧ ((467540439/500000000) ≤ Real.sin (3959/2048) ∧ Real.sin (3959/2048) ≤ (9350808781/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 17 (by norm_num) (143/256) 143 256 (861665/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 142 256 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((-2294112989/2500000000) ≤ Real.cos (5597/2048) ∧ Real.cos (5597/2048) ≤ (-1835290391/2000000000)) ∧ ((993501683/2500000000) ≤ Real.sin (5597/2048) ∧ Real.sin (5597/2048) ≤ (3974006733/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 18 (by norm_num) (143/256) 143 256 (3338353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 142 256 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt187 : ((-2350426909/2500000000) ≤ Real.cos (3573/1024) ∧ Real.cos (3573/1024) ≤ (-1880341527/2000000000)) ∧ ((-212939743/625000000) ≤ Real.sin (3573/1024) ∧ Real.sin (3573/1024) ≤ (-3407035887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp188 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 19 (by norm_num) (143/256) 143 256 (809759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 142 256 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt190 : ((-4845476749/10000000000) ≤ Real.cos (8615/2048) ∧ Real.cos (8615/2048) ≤ (-1211369187/2500000000)) ∧ ((-4373824273/5000000000) ≤ Real.sin (8615/2048) ∧ Real.sin (8615/2048) ≤ (-1749529709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp191 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 20 (by norm_num) (143/256) 143 256 (786887/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((20:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1592301/8388608) :=
  rpow_hi 20 (by norm_num) (71/128) 142 256 (1592301/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt193 : ((879259937/5000000000) ≤ Real.cos (10013/2048) ∧ Real.cos (10013/2048) ≤ (14068159/80000000)) ∧ ((-1230520773/1250000000) ≤ Real.sin (10013/2048) ∧ Real.sin (10013/2048) ≤ (-9844166183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp194 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 21 (by norm_num) (143/256) 143 256 (3062923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((21:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (774893/4194304) :=
  rpow_hi 21 (by norm_num) (71/128) 142 256 (774893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt196 : ((1840858581/2500000000) ≤ Real.cos (5673/1024) ∧ Real.cos (5673/1024) ≤ (294537373/400000000)) ∧ ((-6766079733/10000000000) ≤ Real.sin (5673/1024) ∧ Real.sin (5673/1024) ≤ (-1691519933/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp197 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 22 (by norm_num) (143/256) 143 256 (746089/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((22:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1510307/8388608) :=
  rpow_hi 22 (by norm_num) (71/128) 142 256 (1510307/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt199 : ((9926201659/10000000000) ≤ Real.cos (12619/2048) ∧ Real.cos (12619/2048) ≤ (496310083/500000000)) ∧ ((-1212650249/10000000000) ≤ Real.sin (12619/2048) ∧ Real.sin (12619/2048) ≤ (-151581281/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp200 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 23 (by norm_num) (143/256) 143 256 (2911165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((23:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1473523/8388608) :=
  rpow_hi 23 (by norm_num) (71/128) 142 256 (1473523/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt202 : ((8899171577/10000000000) ≤ Real.cos (485/1024) ∧ Real.cos (485/1024) ≤ (4449585789/5000000000)) ∧ ((2280610951/5000000000) ≤ Real.sin (485/1024) ∧ Real.sin (485/1024) ≤ (4561221903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp203 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 24 (by norm_num) (143/256) 143 256 (2842773/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((24:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2878289/16777216) :=
  rpow_hi 24 (by norm_num) (71/128) 142 256 (2878289/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt205 : ((501969497/1000000000) ≤ Real.cos (535/512) ∧ Real.cos (535/512) ≤ (5019694971/10000000000)) ∧ ((4324426621/5000000000) ≤ Real.sin (535/512) ∧ Real.sin (535/512) ≤ (8648853243/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp206 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 25 (by norm_num) (143/256) 143 256 (2778683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((25:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2813847/16777216) :=
  rpow_hi 25 (by norm_num) (71/128) 142 256 (2813847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((-14039689/625000000) ≤ Real.cos (3263/2048) ∧ Real.cos (3263/2048) ≤ (-224635023/10000000000)) ∧ ((2499369159/2500000000) ≤ Real.sin (3263/2048) ∧ Real.sin (3263/2048) ≤ (9997476637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (679617/4194304) ≤ (((26:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 26 (by norm_num) (143/256) 143 256 (679617/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((26:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (688323/4194304) :=
  rpow_hi 26 (by norm_num) (71/128) 142 256 (688323/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((-5233568999/10000000000) ≤ Real.cos (4345/2048) ∧ Real.cos (4345/2048) ≤ (-2616784499/5000000000)) ∧ ((2130283953/2500000000) ≤ Real.sin (4345/2048) ∧ Real.sin (4345/2048) ≤ (8521135813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp212 : (1330879/8388608) ≤ (((27:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 27 (by norm_num) (143/256) 143 256 (1330879/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((27:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2696253/16777216) :=
  rpow_hi 27 (by norm_num) (71/128) 142 256 (2696253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((-9628459089/10000000000) ≤ Real.cos (3497/1024) ∧ Real.cos (3497/1024) ≤ (-601778693/625000000)) ∧ ((-2700513947/10000000000) ≤ Real.sin (3497/1024) ∧ Real.sin (3497/1024) ≤ (-1350256973/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((-9439435379/10000000000) ≤ Real.cos (5745/2048) ∧ Real.cos (5745/2048) ≤ (-4719717689/5000000000)) ∧ ((1650534741/5000000000) ≤ Real.sin (5745/2048) ∧ Real.sin (5745/2048) ≤ (3301069483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((8538997361/10000000000) ≤ Real.cos (1121/2048) ∧ Real.cos (1121/2048) ≤ (4269498681/5000000000)) ∧ ((325273467/625000000) ≤ Real.sin (1121/2048) ∧ Real.sin (1121/2048) ≤ (5204375473/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((-4319482677/5000000000) ≤ Real.cos (7515/2048) ∧ Real.cos (7515/2048) ≤ (-8638965353/10000000000)) ∧ ((-5036693123/10000000000) ≤ Real.sin (7515/2048) ∧ Real.sin (7515/2048) ≤ (-2518346561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-499441221/1000000000) ≤ Real.cos (67/32) ∧ Real.cos (67/32) ≤ (-4994412209/10000000000)) ∧ ((8663477747/10000000000) ≤ Real.sin (67/32) ∧ Real.sin (67/32) ≤ (2165869437/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((-3408144911/5000000000) ≤ Real.cos (8115/2048) ∧ Real.cos (8115/2048) ≤ (-6816289821/10000000000)) ∧ ((-3658489889/5000000000) ≤ Real.sin (8115/2048) ∧ Real.sin (8115/2048) ≤ (-7316979777/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((3910294027/5000000000) ≤ Real.cos (5745/1024) ∧ Real.cos (5745/1024) ≤ (1564117611/2000000000)) ∧ ((-6232046413/10000000000) ≤ Real.sin (5745/1024) ∧ Real.sin (5745/1024) ≤ (-1558011603/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((6957954421/10000000000) ≤ Real.cos (1641/2048) ∧ Real.cos (1641/2048) ≤ (3478977211/5000000000)) ∧ ((1436480007/2000000000) ≤ Real.sin (1641/2048) ∧ Real.sin (1641/2048) ≤ (1795600009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-334090633/625000000) ≤ Real.cos (1093/512) ∧ Real.cos (1093/512) ≤ (-5345450127/10000000000)) ∧ ((8451400057/10000000000) ≤ Real.sin (1093/512) ∧ Real.sin (1093/512) ≤ (4225700029/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-9779353109/10000000000) ≤ Real.cos (6865/2048) ∧ Real.cos (6865/2048) ≤ (-2444838277/2500000000)) ∧ ((-208907941/1000000000) ≤ Real.sin (6865/2048) ∧ Real.sin (6865/2048) ≤ (-2089079409/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-2379172977/10000000000) ≤ Real.cos (9159/2048) ∧ Real.cos (9159/2048) ≤ (-148698311/625000000)) ∧ ((-9712854161/10000000000) ≤ Real.sin (9159/2048) ∧ Real.sin (9159/2048) ≤ (-121410677/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((3575923617/5000000000) ≤ Real.cos (11283/2048) ∧ Real.cos (11283/2048) ≤ (1430369447/2000000000)) ∧ ((-1747338711/2500000000) ≤ Real.sin (11283/2048) ∧ Real.sin (11283/2048) ≤ (-6989354843/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((4908688407/5000000000) ≤ Real.cos (49/256) ∧ Real.cos (49/256) ≤ (1963475363/2000000000)) ∧ ((59449891/312500000) ≤ Real.sin (49/256) ∧ Real.sin (49/256) ≤ (1902396513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((9174469/20000000) ≤ Real.cos (2241/2048) ∧ Real.cos (2241/2048) ≤ (4587234501/10000000000)) ∧ ((8885790883/10000000000) ≤ Real.sin (2241/2048) ∧ Real.sin (2241/2048) ≤ (2221447721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-3630941003/10000000000) ≤ Real.cos (1989/1024) ∧ Real.cos (1989/1024) ≤ (-1815470501/5000000000)) ∧ ((2329381187/2500000000) ≤ Real.sin (1989/1024) ∧ Real.sin (1989/1024) ≤ (9317524749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-575807797/625000000) ≤ Real.cos (351/128) ∧ Real.cos (351/128) ≤ (-9212924751/10000000000)) ∧ ((972175959/2500000000) ≤ Real.sin (351/128) ∧ Real.sin (351/128) ≤ (3888703837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-9369695251/10000000000) ≤ Real.cos (7165/2048) ∧ Real.cos (7165/2048) ≤ (-37478781/40000000)) ∧ ((-873527723/2500000000) ≤ Real.sin (7165/2048) ∧ Real.sin (7165/2048) ≤ (-3494110891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-4759820803/10000000000) ≤ Real.cos (8635/2048) ∧ Real.cos (8635/2048) ≤ (-2379910401/5000000000)) ∧ ((-4397274893/5000000000) ≤ Real.sin (8635/2048) ∧ Real.sin (8635/2048) ≤ (-1758909957/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((1854568929/10000000000) ≤ Real.cos (10033/2048) ∧ Real.cos (10033/2048) ≤ (185456893/1000000000)) ∧ ((-9826524009/10000000000) ≤ Real.sin (10033/2048) ∧ Real.sin (10033/2048) ≤ (-1228315501/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((4969057007/5000000000) ≤ Real.cos (395/64) ∧ Real.cos (395/64) ≤ (1987622803/2000000000)) ∧ ((-1110805941/10000000000) ≤ Real.sin (395/64) ∧ Real.sin (395/64) ≤ (-55540297/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((1769932313/2000000000) ≤ Real.cos (31/64) ∧ Real.cos (31/64) ≤ (4424830783/5000000000)) ∧ ((931310693/2000000000) ≤ Real.sin (31/64) ∧ Real.sin (31/64) ≤ (2328276733/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((4926499533/10000000000) ≤ Real.cos (1081/1024) ∧ Real.cos (1081/1024) ≤ (2463249767/5000000000)) ∧ ((8702275699/10000000000) ≤ Real.sin (1081/1024) ∧ Real.sin (1081/1024) ≤ (87022757/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-166007383/5000000000) ≤ Real.cos (3285/2048) ∧ Real.cos (3285/2048) ≤ (-66402953/2000000000)) ∧ ((9994486789/10000000000) ≤ Real.sin (3285/2048) ∧ Real.sin (3285/2048) ≤ (999448679/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-5324800917/10000000000) ≤ Real.cos (4367/2048) ∧ Real.cos (4367/2048) ≤ (-1331200229/2500000000)) ∧ ((1058053159/1250000000) ≤ Real.sin (4367/2048) ∧ Real.sin (4367/2048) ≤ (8464425273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-4386763189/5000000000) ≤ Real.cos (5409/2048) ∧ Real.cos (5409/2048) ≤ (-8773526377/10000000000)) ∧ ((4798461723/10000000000) ≤ Real.sin (5409/2048) ∧ Real.sin (5409/2048) ≤ (1199615431/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp241 : (2608231/16777216) ≤ (((28:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 28 (by norm_num) (143/256) 143 256 (2608231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((28:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (330301/2097152) :=
  rpow_hi 28 (by norm_num) (71/128) 142 256 (330301/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 144 256 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((2:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (5695561/8388608) :=
  rpow_hi 2 (by norm_num) (143/256) 143 256 (5695561/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 144 256 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((3:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (9082451/16777216) :=
  rpow_hi 3 (by norm_num) (143/256) 143 256 (9082451/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 144 256 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((4:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (7734159/16777216) :=
  rpow_hi 4 (by norm_num) (143/256) 143 256 (7734159/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 144 256 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((5:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (853473/2097152) :=
  rpow_hi 5 (by norm_num) (143/256) 143 256 (853473/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 144 256 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((6:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (6166655/16777216) :=
  rpow_hi 6 (by norm_num) (143/256) 143 256 (6166655/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 144 256 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((7:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2828939/8388608) :=
  rpow_hi 7 (by norm_num) (143/256) 143 256 (2828939/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 144 256 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((8:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2625607/8388608) :=
  rpow_hi 8 (by norm_num) (143/256) 143 256 (2625607/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 144 256 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((9:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2458421/8388608) :=
  rpow_hi 9 (by norm_num) (143/256) 143 256 (2458421/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 144 256 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((10:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2317909/8388608) :=
  rpow_hi 10 (by norm_num) (143/256) 143 256 (2317909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 144 256 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((11:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (549433/2097152) :=
  rpow_hi 11 (by norm_num) (143/256) 143 256 (549433/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 144 256 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((12:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4186935/16777216) :=
  rpow_hi 12 (by norm_num) (143/256) 143 256 (4186935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 144 256 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((13:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (4003855/16777216) :=
  rpow_hi 13 (by norm_num) (143/256) 143 256 (4003855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 144 256 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((14:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3841495/16777216) :=
  rpow_hi 14 (by norm_num) (143/256) 143 256 (3841495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 144 256 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((15:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (462033/2097152) :=
  rpow_hi 15 (by norm_num) (143/256) 143 256 (462033/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 144 256 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((16:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (445673/2097152) :=
  rpow_hi 16 (by norm_num) (143/256) 143 256 (445673/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 144 256 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((17:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3446665/16777216) :=
  rpow_hi 17 (by norm_num) (143/256) 143 256 (3446665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 144 256 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((18:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1669179/8388608) :=
  rpow_hi 18 (by norm_num) (143/256) 143 256 (1669179/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 144 256 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((19:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3239041/16777216) :=
  rpow_hi 19 (by norm_num) (143/256) 143 256 (3239041/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 144 256 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((20:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (3147553/16777216) :=
  rpow_hi 20 (by norm_num) (143/256) 143 256 (3147553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (9/16) 144 256 (3026713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((21:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (191433/1048576) :=
  rpow_hi 21 (by norm_num) (143/256) 143 256 (191433/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 22 (by norm_num) (9/16) 144 256 (1474269/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((22:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2984361/16777216) :=
  rpow_hi 22 (by norm_num) (143/256) 143 256 (2984361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 23 (by norm_num) (9/16) 144 256 (2875727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((23:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1455585/8388608) :=
  rpow_hi 23 (by norm_num) (143/256) 143 256 (1455585/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 24 (by norm_num) (9/16) 144 256 (701925/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((24:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1421389/8388608) :=
  rpow_hi 24 (by norm_num) (143/256) 143 256 (1421389/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 25 (by norm_num) (9/16) 144 256 (2743963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((25:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (43417/262144) :=
  rpow_hi 25 (by norm_num) (143/256) 143 256 (43417/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 26 (by norm_num) (9/16) 144 256 (2684089/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((26:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2718473/16777216) :=
  rpow_hi 26 (by norm_num) (143/256) 143 256 (2718473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (1313855/8388608) ≤ (((27:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 27 (by norm_num) (9/16) 144 256 (1313855/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((27:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2661763/16777216) :=
  rpow_hi 27 (by norm_num) (143/256) 143 256 (2661763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (2557603/16777216) ≤ (((29:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 29 (by norm_num) (143/256) 143 256 (2557603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((29:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2591471/16777216) :=
  rpow_hi 29 (by norm_num) (71/128) 142 256 (2591471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (2509625/16777216) ≤ (((30:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 30 (by norm_num) (143/256) 143 256 (2509625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((30:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2543195/16777216) :=
  rpow_hi 30 (by norm_num) (71/128) 142 256 (2543195/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (616019/4194304) ≤ (((31:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 31 (by norm_num) (143/256) 143 256 (616019/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((31:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2497357/16777216) :=
  rpow_hi 31 (by norm_num) (71/128) 142 256 (2497357/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (1210381/8388608) ≤ (((32:ℕ)):ℝ)^(-((143/256):ℝ)) :=
  rpow_lo 32 (by norm_num) (143/256) 143 256 (1210381/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((32:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1226881/8388608) :=
  rpow_hi 32 (by norm_num) (71/128) 142 256 (1226881/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (2574501/16777216) ≤ (((28:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 28 (by norm_num) (9/16) 144 256 (2574501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((28:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (652059/4194304) :=
  rpow_hi 28 (by norm_num) (143/256) 143 256 (652059/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (1262091/8388608) ≤ (((29:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 29 (by norm_num) (9/16) 144 256 (1262091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((29:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (319701/2097152) :=
  rpow_hi 29 (by norm_num) (143/256) 143 256 (319701/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (1238251/8388608) ≤ (((30:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 30 (by norm_num) (9/16) 144 256 (1238251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((30:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (1254815/8388608) :=
  rpow_hi 30 (by norm_num) (143/256) 143 256 (1254815/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (607811/4194304) ≤ (((31:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 31 (by norm_num) (9/16) 144 256 (607811/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((31:ℕ)):ℝ)^(-((143/256):ℝ)) ≤ (2464081/16777216) :=
  rpow_hi 31 (by norm_num) (143/256) 143 256 (2464081/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1642634687/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1637100927/2500000000) := imul_px (-1642634687/2500000000) (-1637100927/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-933636177/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-461703967/2500000000) := imul_px (-933636177/5000000000) (-461703967/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (857365313/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (862899073/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-933636177/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-461703967/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5163828567/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5134628753/10000000000) := imul_px (-5163828567/10000000000) (-5134628753/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (220869679/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1795102109/10000000000) := imul_nn (220869679/1250000000) (1795102109/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-346873463/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1683032461/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-50157461/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-51713759/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1970730251/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3974276283/10000000000) := imul_nn (1970730251/5000000000) (3974276283/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2420351643/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (61300609/250000000) := imul_nn (2420351643/10000000000) (61300609/250000000) hp4 hs4 (by norm_num)
  have hS4 : (2207093187/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1145621911/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2320036721/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2400310601/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-711003647/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3520889681/10000000000) := imul_px (-711003647/2000000000) (-3520889681/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2104885931/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-517909583/2500000000) := imul_px (-2104885931/10000000000) (-517909583/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-168490631/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1229645859/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (21515079/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (328672269/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3694717987/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (744401721/2000000000) := imul_nn (3694717987/10000000000) (744401721/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-4486057/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-39963169/2000000000) := imul_px (-4486057/200000000) (-39963169/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2346792939/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1246181373/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-457603/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (16107053/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1740424073/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1707205429/10000000000) := imul_px (-1740424073/10000000000) (-1707205429/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2926373239/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (740135087/2500000000) := imul_nn (2926373239/10000000000) (740135087/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (303184433/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (785157317/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2917221179/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (772349193/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2160675421/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-425375201/2000000000) := imul_px (-2160675421/10000000000) (-425375201/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2350021023/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1158005511/5000000000) := imul_px (-2350021023/10000000000) (-1158005511/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-310861311/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-41928709/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (141800039/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3093543/40000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1159129649/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1176051343/5000000000) := imul_nn (1159129649/5000000000) (1176051343/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-73988657/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-113525713/625000000) := imul_px (-73988657/400000000) (-113525713/625000000) hp9 hs9 (by norm_num)
  have hS9 : (763952743/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (505191999/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1282516269/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-521512829/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1916175589/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (194979159/1000000000) := imul_nn (1916175589/10000000000) (194979159/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (251240649/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (510908841/2500000000) := imul_nn (251240649/1250000000) (510908841/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (670032083/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (740043897/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (727408923/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (500304853/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-726898743/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1421846027/10000000000) := imul_px (-726898743/5000000000) (-1421846027/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (554492811/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (112540341/500000000) := imul_nn (554492811/2500000000) (112540341/500000000) hp11 hs11 (by norm_num)
  have hS11 : (613165423/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1538329561/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2945380167/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1625708263/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2486224219/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2457553539/10000000000) := imul_px (-2486224219/10000000000) (-2457553539/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-562722217/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-536458337/10000000000) := imul_px (-562722217/10000000000) (-536458337/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1259893373/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-459611989/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (47653159/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2714958189/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-114034037/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-543605911/10000000000) := imul_px (-114034037/2000000000) (-543605911/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2372090491/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-292935851/1250000000) := imul_px (-2372090491/10000000000) (-292935851/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-915031779/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1462829889/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (10567459/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (371471381/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (830653333/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (423350757/2500000000) := imul_nn (830653333/5000000000) (423350757/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1626680299/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-797329989/5000000000) := imul_px (-1626680299/10000000000) (-797329989/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-42189223/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (230573139/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-40402821/250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1223188597/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2180096971/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (551828457/2500000000) := imul_nn (2180096971/10000000000) (551828457/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (433000773/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (91472649/2000000000) := imul_nn (433000773/10000000000) (91472649/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (2011340079/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2437886967/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1183112067/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-95728169/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (479375371/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (987297749/10000000000) := imul_nn (479375371/5000000000) (987297749/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (382686717/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1943423377/10000000000) := imul_nn (382686717/2000000000) (1943423377/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2970090821/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (856296179/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (365160759/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (47103921/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-395136331/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-381362559/5000000000) := imul_px (-395136331/5000000000) (-381362559/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1924590849/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1953662701/10000000000) := imul_nn (1924590849/10000000000) (1953662701/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2179818159/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1331229799/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2654912367/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1565630363/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1886511051/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-928893369/5000000000) := imul_px (-1886511051/10000000000) (-928893369/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (377629027/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (782362859/10000000000) := imul_nn (377629027/5000000000) (782362859/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (73326777/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (40233643/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3410170421/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (782724717/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-369552811/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-7107629/39062500) := imul_px (-369552811/2000000000) (-7107629/39062500) hp19 hc19 (by norm_num)
  have hi19 : (-717610221/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-43189171/625000000) := imul_px (-717610221/10000000000) (-43189171/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-1554456947/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-253720041/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (13462801/50000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3222596849/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-181110279/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-87763159/1000000000) := imul_px (-181110279/2000000000) (-87763159/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1702930041/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1673920573/10000000000) := imul_px (-1702930041/10000000000) (-1673920573/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1230004171/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-946255877/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (989630159/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (387169069/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (352070439/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (187404269/5000000000) := imul_nn (352070439/10000000000) (187404269/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1835352969/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1809980253/10000000000) := imul_px (-1835352969/10000000000) (-1809980253/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2107937903/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-94856451/625000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-84572281/1000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-261303977/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (335895853/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (686286739/5000000000) := imul_nn (335895853/2500000000) (686286739/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-242607483/2000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1184302573/10000000000) := imul_px (-242607483/2000000000) (-1184302573/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-764354491/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-72564869/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-82350409/400000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-28912131/200000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2983363/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (218329759/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (442527703/2500000000) := imul_nn (218329759/1250000000) (442527703/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-188863633/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-83927601/5000000000) := imul_px (-188863633/10000000000) (-83927601/5000000000) hp23 hs23 (by norm_num)
  have hS23 : (982283581/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (812490537/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1123811929/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-201682719/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2914243/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (752789871/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (766627411/5000000000) := imul_nn (752789871/5000000000) (766627411/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (403145393/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (832772569/10000000000) := imul_nn (403145393/5000000000) (832772569/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2487863323/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (394779487/1250000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-90083317/625000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-780689183/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2849451/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (23062038206739564019/512000000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (69499/65536) (70213/65536) hx25r (by norm_num)
  have hd25 := dtrig _ (2183/2048) (357/65536) (by norm_num) hx25
  have hc25r : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442343571/5000000000) := cos_encl2 _ (2183/2048) (isub (1197315167/2500000000) (2442343571/5000000000) (imul_nn (4836938021/10000000000) (4837009789/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-47677353/10000000000) (47677353/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8778682261/10000000000) := sin_encl2 _ (2183/2048) (iadd (1745170853/2000000000) (8778682261/10000000000) (imul_nn (8752203333/10000000000) (8752333193/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6587267/2500000000) (6587267/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2442343571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8778682261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (803245473/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (829617779/10000000000) := imul_nn (803245473/10000000000) (829617779/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (731741643/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (745487957/5000000000) := imul_nn (731741643/5000000000) (745487957/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (822777199/2500000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (159514147/400000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (11075107/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (710286731/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2788557/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (186744319269723119229/4096000000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687333/1048576) (1699035/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3307/2048) (5851/1048576) (by norm_num) hx26
  have hc26r : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47950469/1250000000) := cos_encl2 _ (3307/2048) (isub (-495101799/10000000000) (-47950469/1250000000) (imul_py (-109839049/2500000000) (-87869871/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55745603/10000000000) (55745603/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (999279523/1000000000) := sin_encl2 _ (3307/2048) (iadd (998773653/1000000000) (999279523/1000000000) (imul_nn (1998037623/2000000000) (1998068729/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-490317/2000000000) (490317/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47950469/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (999279523/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-82291341/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-6295271/1000000000) := imul_px (-82291341/10000000000) (-6295271/1000000000) hp26 hc26 (by norm_num)
  have hi26 : (1639074393/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1660911983/10000000000) := imul_nn (1639074393/10000000000) (1660911983/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (641763491/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (784980193/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1661224607/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1185599357/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (337031/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1365595/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (23613435206089495091/512000000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241401/1048576) (2252935/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4389/2048) (5767/1048576) (by norm_num) hx27
  have hc27r : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-536910077/1000000000) := cos_encl2 _ (4389/2048) (isub (-5461654101/10000000000) (-536910077/1000000000) (imul_py (-1353854597/2500000000) (-5415336483/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-46235713/10000000000) (46235713/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1054565241/1250000000) := sin_encl2 _ (4389/2048) (iadd (4188413457/5000000000) (1054565241/1250000000) (imul_nn (262706589/312500000) (4203368997/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-14891967/5000000000) (14891967/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-536910077/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1054565241/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-111138933/1250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-862862301/10000000000) := imul_px (-111138933/1250000000) (-862862301/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (673115337/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (686697493/5000000000) := imul_nn (673115337/5000000000) (686697493/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (2319705991/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (382754833/1250000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (3007455281/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (37445937/100000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2642403/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2677027/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47759237667662782593/1024000000000000000) := imul_nn (95495982954828972893/2048000000000000000) (47759237667662782593/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (21677/8192) (21771/8192) hx28r (by norm_num)
  have hd28 := dtrig _ (5431/2048) (47/8192) (by norm_num) hx28
  have hc28r : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8797431983/10000000000) := cos_encl2 _ (5431/2048) (isub (-4425776547/5000000000) (-8797431983/10000000000) (imul_py (-4412282579/5000000000) (-8824419919/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-843373/312500000) (843373/312500000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (950913807/2000000000) := sin_encl2 _ (5431/2048) (iadd (2326616587/5000000000) (950913807/2000000000) (imul_nn (2351931197/5000000000) (940787963/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2531461/500000000) (2531461/500000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8797431983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (950913807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1412382521/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1385591069/10000000000) := imul_px (-1412382521/10000000000) (-1385591069/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (732881861/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (758654457/10000000000) := imul_nn (732881861/10000000000) (758654457/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (90732347/1000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (335289519/2000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1870168571/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4503248157/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1295733/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2625783/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3088780057297459239/65536000000000000) := imul_nn (24125411885910063547/512000000000000000) (3088780057297459239/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1644889/524288) (1650855/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6437/2048) (2983/524288) (by norm_num) hx29
  have hc29r : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999974343/1000000000) := cos_encl2 _ (6437/2048) (isub (-312502281/312500000) (-999974343/1000000000) (imul_py (-9999989141/10000000000) (-9999827281/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-83851/10000000000) (83851/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (21079433/5000000000) := sin_encl2 _ (6437/2048) (iadd (-7163367/1000000000) (21079433/5000000000) (imul_py (-7368761/5000000000) (-7368641/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-14224037/2500000000) (14224037/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-999974343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (21079433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-782550027/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1544594473/10000000000) := imul_px (-782550027/5000000000) (-1544594473/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-2242261/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (6598237/10000000000) := imul_px (-2242261/2000000000) (6598237/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-82222073/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (65926561/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3729125837/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2254923197/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1271595/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2577209/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (194946430324675516253/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (389984692978867778677/8192000000000000000) := imul_nn (194946430324675516253/4096000000000000000) (389984692978867778677/8192000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3787499/1048576) (3799317/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (7409/2048) (5909/1048576) (by norm_num) hx30
  have hc30r : (-356551797/400000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4431000417/5000000000) := cos_encl2 _ (7409/2048) (isub (-356551797/400000000) (-4431000417/5000000000) (imul_py (-4443984221/5000000000) (-8887827317/10000000000) pt84.1 hd30.1 (by norm_num)) (imul_nx (-25826483/10000000000) (25826483/10000000000) pt84.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-463309999/1000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-906571033/2000000000) := sin_encl2 _ (7409/2048) (iadd (-463309999/1000000000) (-906571033/2000000000) (imul_py (-4583013963/10000000000) (-572867649/1250000000) pt84.2 hd30.1 (by norm_num)) (imul_nx (-50086027/10000000000) (50086027/10000000000) pt84.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-356551797/400000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-4431000417/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-463309999/1000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-906571033/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-1369280369/10000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-167919337/1250000000) := imul_px (-1369280369/10000000000) (-167919337/1250000000) hp30 hc30 (by norm_num)
  have hi30 : (-355853647/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-137423419/2000000000) := imul_px (-355853647/5000000000) (-137423419/2000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2027056953/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-605750787/5000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (3017418543/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (3822729299/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (312169/2097152) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1265541/8388608) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31r : (196825844599420834083/4096000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (12304512714174210929/256000000000000000) := imul_nn (196825844599420834083/4096000000000000000) (12304512714174210929/256000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4268629/1048576) (4280747/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (8349/2048) (6059/1048576) (by norm_num) hx31
  have hc31r : (-1496033923/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5891047431/10000000000) := cos_encl2 _ (8349/2048) (isub (-1496033923/2500000000) (-5891047431/10000000000) (imul_py (-47501129/80000000) (-2968770999/5000000000) pt87.1 hd31.1 (by norm_num)) (imul_nx (-46494567/10000000000) (46494567/10000000000) pt87.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-1616140231/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8011947727/10000000000) := sin_encl2 _ (8349/2048) (iadd (-1616140231/2000000000) (-8011947727/10000000000) (imul_py (-8046391607/10000000000) (-321850291/400000000) pt87.2 hd31.1 (by norm_num)) (imul_nx (-8577387/2500000000) (8577387/2500000000) pt87.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-1496033923/2500000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5891047431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-1616140231/2000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-8011947727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-180558421/2000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-876904671/10000000000) := imul_px (-180558421/2000000000) (-876904671/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-1219088867/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-238521739/2000000000) := imul_px (-1219088867/10000000000) (-238521739/2000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1464924529/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-417681249/2000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (449582419/2500000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (657530151/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2453757/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2487207/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32r : (198645584740717615943/4096000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (397384744351022921769/8192000000000000000) := imul_nn (198645584740717615943/4096000000000000000) (397384744351022921769/8192000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4734483/1048576) (4746733/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (9259/2048) (6125/1048576) (by norm_num) hx32
  have hc32r : (-244951409/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-922443457/5000000000) := cos_encl2 _ (9259/2048) (isub (-244951409/1250000000) (-922443457/5000000000) (imul_py (-47556633/250000000) (-951116433/5000000000) pt90.1 hd32.1 (by norm_num)) (imul_nx (-1792061/312500000) (1792061/312500000) pt90.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-4914256927/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-980612313/1000000000) := sin_encl2 _ (9259/2048) (iadd (-4914256927/5000000000) (-980612313/1000000000) (imul_py (-2454350559/2500000000) (-2454308687/2500000000) pt90.2 hd32.1 (by norm_num)) (imul_nx (-5555809/5000000000) (5555809/5000000000) pt90.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-244951409/1250000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-922443457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-4914256927/5000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-980612313/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-72627647/2500000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-53964903/2000000000) := imul_px (-72627647/2500000000) (-53964903/2000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1457068233/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-71709881/500000000) := imul_px (-1457068233/10000000000) (-71709881/500000000) hp32 hs32 (by norm_num)
  have hS32 : (-1610179823/5000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-58955769/250000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (341261443/10000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (149490373/1250000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (210029927/2000000000) (289329187/2000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (191016427/400000000) (2092372517/1250000000) hT hI32 (by norm_num)
  have e3 := icmul (-72627647/78125000) (-53964903/62500000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-1735389253/5000000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (9551241591/10000000000) := iadd (-1735389253/5000000000) (9551241591/10000000000) (iadd (582556031/1000000000) (18185626071/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-22537210533/5000000000) (-32999685661/10000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-134307757/2500000000) (-75983993/5000000000) hM hI32 (by norm_num)
  have f3 := icmul (-1457068233/312500000) (-71709881/15625000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (24296769/250000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (14163728823/10000000000) := isub (24296769/250000000) (14163728823/10000000000) (isub (-1123061327/250000000) (-32462454633/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (120156229/10000000000) (32625701/2500000000) hM hr32 (by norm_num)
  have u2 := imul_px (-10197076457/5000000000) (-1003465637/500000000) hT hi32 (by norm_num)
  have hY := iadd (-4054799337/2000000000) (-1246175621/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4066190739/10000000000) (-3775764581/10000000000) hT hr32 (by norm_num)
  have v2 := imul_nx (638666127/10000000000) (654542371/10000000000) hM hi32 (by norm_num)
  have hYI := isub (-472073311/1000000000) (-1103607677/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1961569017321/10000000000) (-392121485829/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7106027603/5000000000) (1913611889/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (52901994867/10000000000) (56985656863/10000000000) hw hr32 (by norm_num)
  have g2 := imul_px (-557652619/2500000000) (-81531583/400000000) hwi hi32 (by norm_num)
  have hZ := iadd (50671384391/10000000000) (6868420911/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-444739613/10000000000) (-38347609/1000000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (281189850863/10000000000) (142906995099/5000000000) hw hi32 (by norm_num)
  have hZI := isub (-286258729811/10000000000) (-281573326953/10000000000) g3 g4 (by norm_num)
  have hPR2 : (828822899/1250000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (19831332037/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2433620671/10000000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (7895415753/5000000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (828822899/1250000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2433620671/10000000000)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 32 σ t (141/256) (71/128) (114661/8192) (2487207/16777216) (828822899/1250000000) (2433620671/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (141/256) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-115/256) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11452975/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6566291459/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6543543923/10000000000) := imul_px (-6566291459/10000000000) (-6543543923/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-471081011/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-465446031/2500000000) := imul_px (-471081011/2500000000) (-465446031/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3433708541/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3456456077/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-471081011/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-465446031/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2290185/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt94.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt94.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt94.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt94.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5170599861/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-205667719/400000000) := imul_px (-5170599861/10000000000) (-205667719/400000000) hp3 hc3 (by norm_num)
  have hi3 : (349442549/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (6931993/39062500) := imul_nn (349442549/2000000000) (6931993/39062500) hp3 hs3 (by norm_num)
  have hS3 : (-43422283/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-842618449/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-137111299/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-21798479/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3909189/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt95.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt95.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt95.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt95.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3930499073/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (990937577/2500000000) := imul_nn (3930499073/10000000000) (990937577/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1218684037/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1234873879/5000000000) := imul_nn (1218684037/5000000000) (1234873879/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2193607753/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (227851341/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (92010271/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1191276921/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6914177/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt96.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3544901373/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1755264931/5000000000) := imul_px (-3544901373/10000000000) (-1755264931/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-530584153/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-417737699/2000000000) := imul_px (-530584153/2500000000) (-417737699/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-67564681/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-308004113/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (177920163/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (293865347/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6253583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt97.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3695950447/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3723132473/10000000000) := imul_nn (3695950447/10000000000) (3723132473/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-202668617/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-556209/31250000) := imul_px (-202668617/10000000000) (-556209/31250000) hp6 hs6 (by norm_num)
  have hS6 : (2344656827/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2491116021/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-12374227/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (115878467/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5744549/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt98.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1758912657/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1726013591/10000000000) := imul_px (-1758912657/10000000000) (-1726013591/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1457732673/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (294944617/1000000000) := imul_nn (1457732673/5000000000) (294944617/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (58574417/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (76510243/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (722679223/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3065324637/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1334305/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt99.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt99.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt99.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt99.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-536155251/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2110934413/10000000000) := imul_px (-536155251/2500000000) (-2110934413/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2364585167/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-582661497/2500000000) := imul_px (-2364585167/10000000000) (-582661497/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-779438417/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1345831983/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (21045269/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (734678649/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1250493/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt100.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt100.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt100.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt100.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2331478081/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2365609369/10000000000) := imul_nn (2331478081/10000000000) (2365609369/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-22909209/125000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-899544151/5000000000) := imul_px (-22909209/125000000) (-899544151/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (772601247/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (509888693/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-261320999/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-1064409653/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2359983/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (950782329/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1934609489/10000000000) := imul_nn (950782329/5000000000) (1934609489/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (2024281689/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (411496553/2000000000) := imul_nn (2024281689/10000000000) (411496553/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (534833181/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4727019/16000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (358838347/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (124134139/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2239291/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-147243373/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-144020439/1000000000) := imul_px (-147243373/1000000000) (-144020439/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (551468291/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (223888277/1000000000) := imul_nn (551468291/2500000000) (223888277/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (48069287/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (302836497/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1461774929/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1615977941/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1067253/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt103.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt103.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt103.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt103.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1240789099/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-981163/4000000) := imul_px (-1240789099/5000000000) (-981163/4000000) hp12 hc12 (by norm_num)
  have hi12 : (-116604953/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-557151883/10000000000) := imul_px (-116604953/2000000000) (-557151883/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1279846023/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-187745003/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2340525093/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2674803999/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (127653/524288) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt104.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-137277627/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-261587971/5000000000) := imul_px (-137277627/2500000000) (-261587971/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1188385919/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2348410891/10000000000) := imul_px (-1188385919/5000000000) (-2348410891/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1828956531/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1461900957/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-7249349/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (81598277/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3921519/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt105.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt105.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt105.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt105.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (334946417/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (341319879/2000000000) := imul_nn (334946417/2000000000) (341319879/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1612564807/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-790409303/5000000000) := imul_px (-1612564807/10000000000) (-790409303/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-77112223/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (122349219/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-51525361/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-627212749/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3775297/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt106.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2175971019/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (440689221/2000000000) := imul_nn (2175971019/10000000000) (440689221/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (225941169/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (19080421/400000000) := imul_nn (225941169/5000000000) (19080421/400000000) hp15 hs15 (by norm_num)
  have hS15 : (2021746573/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2448144543/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-598464607/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-777414973/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (56929/262144) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt107.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt107.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt107.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt107.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (470302727/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (121197703/1250000000) := imul_nn (470302727/5000000000) (121197703/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (961139153/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1952464941/10000000000) := imul_nn (961139153/5000000000) (1952464941/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2962352027/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3417726167/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (181337273/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (73440623/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1761903/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt108.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt108.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt108.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt108.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-809255597/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-781540429/10000000000) := imul_px (-809255597/10000000000) (-781540429/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (383371973/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (973022523/5000000000) := imul_nn (383371973/2000000000) (973022523/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (215309643/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1318092869/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2642208957/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1560547507/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3414599/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt109.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt109.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt109.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt109.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-94674009/500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-466229853/2500000000) := imul_px (-94674009/500000000) (-466229853/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (738009993/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (152961613/2000000000) := imul_nn (738009993/10000000000) (152961613/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (207693/8000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (385633163/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (67604379/200000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3885903079/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1657207/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt110.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt110.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt110.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt110.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1840804563/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-226572971/1250000000) := imul_px (-1840804563/10000000000) (-226572971/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-147087343/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-708944271/10000000000) := imul_px (-147087343/2000000000) (-708944271/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1581188313/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-520658721/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (528956447/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (397119851/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3184597/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3222087/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt111.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt111.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt111.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt111.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-111098123/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-430667917/5000000000) := imul_px (-111098123/1250000000) (-430667917/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1711425487/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1682675557/10000000000) := imul_px (-1711425487/10000000000) (-1682675557/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2469973297/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-475663319/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (233339187/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1494283251/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3099567/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1568327/8388608) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt112.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt112.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt112.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt112.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (369376171/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (196535167/5000000000) := imul_nn (369376171/10000000000) (196535167/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1831868413/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1806193783/10000000000) := imul_px (-1831868413/10000000000) (-1806193783/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1050298563/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-754791471/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-179702333/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-77977633/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3020609/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3057307/16777216) := rpow_mid 22 (by norm_num) rp61 rp62 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt113.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt113.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt113.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt113.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (169484927/1250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (276942823/2000000000) := imul_nn (169484927/1250000000) (276942823/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-599469313/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-585212737/5000000000) := imul_px (-599469313/5000000000) (-585212737/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-74471771/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-124868827/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2097450291/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-741168003/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2947041/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (2983363/16777216) := rpow_mid 23 (by norm_num) rp64 rp65 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt114.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt114.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt114.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt114.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (218566607/1250000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (221480267/1250000000) := imul_nn (218566607/1250000000) (221480267/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-8497419/500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-148974321/10000000000) := imul_px (-8497419/500000000) (-148974321/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (501907573/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1646973309/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2267398671/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-1631310327/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (719571/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2914243/16777216) := rpow_mid 24 (by norm_num) rp67 rp68 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (364398830241417481661/8192000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (524263/1048576) (535577/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1035/2048) (5657/1048576) (by norm_num) hx24
  have hc24r : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8776067383/10000000000) := cos_encl2 _ (1035/2048) (isub (4361851403/5000000000) (8776067383/10000000000) (imul_nn (4374910713/5000000000) (8749948763/10000000000) pt115.1 hd24.1 (by norm_num)) (imul_px (-1305931/500000000) (1305931/500000000) pt115.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4888527199/10000000000) := sin_encl2 _ (1035/2048) (iadd (4794045921/10000000000) (4888527199/10000000000) (imul_nn (1210312833/2500000000) (1210330447/2500000000) pt115.2 hd24.1 (by norm_num)) (imul_px (-47205411/10000000000) (47205411/10000000000) pt115.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8776067383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4888527199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1496630561/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1524424133/10000000000) := imul_nn (1496630561/10000000000) (1524424133/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (822462181/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (849148999/10000000000) := imul_nn (822462181/10000000000) (849148999/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2500445707/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1585698721/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-144493649/1000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-48885083/625000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (1406921/8388608) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2849451/16777216) := rpow_mid 25 (by norm_num) rp70 rp71 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (46134940119388055027/1024000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (280847/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2205/2048) (1393/262144) (by norm_num) hx25
  have hc25r : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197373881/2500000000) := cos_encl2 _ (2205/2048) (isub (234793207/500000000) (1197373881/2500000000) (imul_nn (4742646351/10000000000) (4742713313/10000000000) pt116.1 hd25.1 (by norm_num)) (imul_px (-46782211/10000000000) (46782211/10000000000) pt116.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828989457/10000000000) := sin_encl2 _ (2205/2048) (iadd (4389230401/5000000000) (8828989457/10000000000) (imul_nn (440183149/500000000) (8803787279/10000000000) pt116.2 hd25.1 (by norm_num)) (imul_px (-12601089/5000000000) (12601089/5000000000) pt116.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197373881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8828989457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (78758119/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (162690077/2000000000) := imul_nn (78758119/1000000000) (162690077/2000000000) hp25 hc25 (by norm_num)
  have hi25 : (92019147/625000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (749760057/5000000000) := imul_nn (92019147/625000000) (749760057/5000000000) hp25 hs25 (by norm_num)
  have hS25 : (3288026897/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3984847827/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (13684931/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (358679393/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2753287/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2788557/16777216) := rpow_mid 26 (by norm_num) rp73 rp74 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (373576607145972792957/8192000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1698601/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3329/2048) (5847/1048576) (by norm_num) hx26
  have hc26r : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-98192093/2000000000) := cos_encl2 _ (3329/2048) (isub (-602324889/10000000000) (-98192093/2000000000) (imul_py (-546646927/10000000000) (-546638427/10000000000) pt117.1 hd26.1 (by norm_num)) (imul_px (-27838981/5000000000) (27838981/5000000000) pt117.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (624255991/625000000) := sin_encl2 _ (3329/2048) (iadd (9981844267/10000000000) (624255991/625000000) (imul_nn (2496223111/2500000000) (9985047679/10000000000) pt117.2 hd26.1 (by norm_num)) (imul_nx (-3048177/10000000000) (3048177/10000000000) pt117.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-98192093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (624255991/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-3128531/312500000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-31473/3906250) := imul_px (-3128531/312500000) (-31473/3906250) hp26 hc26 (by norm_num)
  have hi26 : (819053711/5000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (103758181/625000000) := imul_nn (819053711/5000000000) (103758181/625000000) hp26 hs26 (by norm_num)
  have hS26 : (637582781/2000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3904276947/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (416369321/2500000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1188744841/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (337031/2097152) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (1365595/8388608) := rpow_mid 27 (by norm_num) rp76 rp77 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (47237993861601751603/1024000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252539/1048576) (2264325/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4411/2048) (5893/1048576) (by norm_num) hx27
  have hc27r : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2729203887/5000000000) := cos_encl2 _ (4411/2048) (isub (-694040899/1250000000) (-2729203887/5000000000) (imul_py (-1101082191/2000000000) (-5505324011/10000000000) pt118.1 hd27.1 (by norm_num)) (imul_px (-46916237/10000000000) (46916237/10000000000) pt118.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (32730551/39062500) := sin_encl2 _ (4411/2048) (iadd (831700837/1000000000) (32730551/39062500) (imul_nn (1669589759/2000000000) (8348080631/10000000000) pt118.2 hd27.1 (by norm_num)) (imul_nx (-1237617/400000000) (1237617/400000000) pt118.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2729203887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (32730551/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-451936141/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-219303683/2500000000) := imul_px (-451936141/5000000000) (-219303683/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (1336617301/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (682017163/5000000000) := imul_nn (1336617301/10000000000) (682017163/5000000000) hp27 hs27 (by norm_num)
  have hS27 : (2284041623/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (605412443/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (600418917/2000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (467690501/1250000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2642403/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (2677027/16777216) := rpow_mid 28 (by norm_num) rp79 rp80 h1 h2
  have hx28r : (191036950670545298269/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (191036950670545298269/4096000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2786673/1048576) (2798223/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (2727/1024) (5775/1048576) (by norm_num) hx28
  have hc28r : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8851341011/10000000000) := cos_encl2 _ (2727/1024) (isub (-445109719/500000000) (-8851341011/10000000000) (imul_py (-887683501/1000000000) (-8876700381/10000000000) pt119.1 hd28.1 (by norm_num)) (imul_px (-2535937/1000000000) (2535937/1000000000) pt119.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1163357539/2500000000) := sin_encl2 _ (2727/1024) (iadd (455558253/1000000000) (1163357539/2500000000) (imul_nn (2302235713/5000000000) (230227063/500000000) pt119.2 hd28.1 (by norm_num)) (imul_nx (-763889/156250000) (763889/156250000) pt119.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8851341011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1163357539/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-1420463009/10000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-697040857/5000000000) := imul_px (-1420463009/10000000000) (-697040857/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (143500387/2000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (742516409/10000000000) := imul_nn (143500387/2000000000) (742516409/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (431789307/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1632980501/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (92989913/250000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4484040417/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1295733/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2625783/16777216) := rpow_mid 29 (by norm_num) rp82 rp83 h1 h2
  have hx29r : (48262188395246328251/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (188568566479293/4000000000000) := imul_nn (48262188395246328251/1024000000000000000) (188568566479293/4000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3301693/1048576) (3313347/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (1615/512) (5827/1048576) (by norm_num) hx29
  have hc29r : (-2499974747/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2499583167/2500000000) := cos_encl2 _ (1615/512) (isub (-2499974747/2500000000) (-2499583167/2500000000) (imul_py (-399967721/400000000) (-9999038631/10000000000) pt120.1 hd29.1 (by norm_num)) (imul_nx (-705963/10000000000) (705963/10000000000) pt120.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-45651229/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14294143/2000000000) := sin_encl2 _ (1615/512) (iadd (-45651229/2500000000) (-14294143/2000000000) (imul_py (-127038797/10000000000) (-63518417/5000000000) pt120.2 hd29.1 (by norm_num)) (imul_nx (-55566119/10000000000) (55566119/10000000000) pt120.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2499974747/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2499583167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-45651229/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-14294143/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1565072821/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1544376561/10000000000) := imul_px (-1565072821/10000000000) (-1544376561/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-3572411/1250000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-1103961/1000000000) := imul_px (-3572411/1250000000) (-1103961/1000000000) hp29 hs29 (by norm_num)
  have hS29 : (-701494207/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (4430197/500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (230688577/625000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (4473000807/10000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1271595/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2577209/16777216) := rpow_mid 30 (by norm_num) rp85 rp86 h1 h2
  have hx30r : (389984692978655885149/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (23808381671641399/500000000000000) := imul_nn (389984692978655885149/8192000000000000000) (23808381671641399/500000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (1899627/524288) (1905557/524288) hx30r (by norm_num)
  have hd30 := dtrig _ (929/256) (2965/524288) (by norm_num) hx30
  have hc30r : (-4431210377/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202329309/2500000000) := cos_encl2 _ (929/256) (isub (-4431210377/5000000000) (-2202329309/2500000000) (imul_py (-2208984911/2500000000) (-4417899173/5000000000) pt121.1 hd30.1 (by norm_num)) (imul_nx (-2648111/1000000000) (2648111/1000000000) pt121.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4732508697/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158123559/2500000000) := sin_encl2 _ (929/256) (iadd (-4732508697/10000000000) (-1158123559/2500000000) (imul_py (-4682538907/10000000000) (-2341232013/5000000000) pt121.2 hd30.1 (by norm_num)) (imul_nx (-4996979/1000000000) (4996979/1000000000) pt121.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-4431210377/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2202329309/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4732508697/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1158123559/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-340347149/2500000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-1335368603/10000000000) := imul_px (-340347149/2500000000) (-1335368603/10000000000) hp30 hc30 (by norm_num)
  have hi30 : (-363488913/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-702220977/10000000000) := imul_px (-363488913/5000000000) (-702220977/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2062882803/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1246764663/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (1482019703/5000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (377077983/1000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (312169/2097152) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (1265541/8388608) := rpow_mid 31 (by norm_num) rp88 rp89 h1 h2
  have hx31r : (393744406853362741539/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (751184700981323/15625000000000) := imul_nn (393744406853362741539/8192000000000000000) (751184700981323/15625000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4280497/1048576) (4292431/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (2093/512) (5967/1048576) (by norm_num) hx31
  have hc31r : (-5893069/10000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5800644011/10000000000) := cos_encl2 _ (2093/512) (isub (-5893069/10000000) (-5800644011/10000000000) (imul_py (-5846903841/10000000000) (-584680917/1000000000) pt122.1 hd31.1 (by norm_num)) (imul_nx (-46165159/10000000000) (46165159/10000000000) pt122.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-8145837527/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4039580843/5000000000) := sin_encl2 _ (2093/512) (iadd (-8145837527/10000000000) (-4039580843/5000000000) (imul_py (-2028141321/2500000000) (-8112433929/10000000000) pt122.2 hd31.1 (by norm_num)) (imul_nx (-33272243/10000000000) (33272243/10000000000) pt122.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-5893069/10000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5800644011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-8145837527/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4039580843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-889053397/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-43172389/500000000) := imul_px (-889053397/10000000000) (-43172389/500000000) hp31 hc31 (by norm_num)
  have hi31 : (-1228915617/10000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-601306873/5000000000) := imul_px (-1228915617/10000000000) (-601306873/5000000000) hp31 hs31 (by norm_num)
  have hS31 : (-14759681/50000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2110212443/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1735123789/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (642041521/2500000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2453757/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2487207/16777216) := rpow_mid 32 (by norm_num) rp91 rp92 h1 h2
  have hx32r : (397384744350810798919/8192000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (24260151319604403/500000000000000) := imul_nn (397384744350810798919/8192000000000000000) (24260151319604403/500000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (2373157/524288) (2379227/524288) hx32r (by norm_num)
  have hd32 := dtrig _ (4641/1024) (3035/524288) (by norm_num) hx32
  have hc32r : (-92442237/500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734912533/10000000000) := cos_encl2 _ (4641/1024) (isub (-92442237/500000000) (-1734912533/10000000000) (imul_py (-1791893649/10000000000) (-223982953/1250000000) pt123.1 hd32.1 (by norm_num)) (imul_nx (-56951091/10000000000) (56951091/10000000000) pt123.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-9848518943/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4913804131/5000000000) := sin_encl2 _ (4641/1024) (iadd (-9848518943/10000000000) (-4913804131/5000000000) (imul_py (-9838146023/10000000000) (-4918990591/5000000000) pt123.2 hd32.1 (by norm_num)) (imul_nx (-259323/250000000) (259323/250000000) pt123.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-92442237/500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1734912533/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-9848518943/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-4913804131/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-5481791/200000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-253740177/10000000000) := imul_px (-5481791/200000000) (-253740177/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1460033969/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-287467987/2000000000) := imul_px (-1460033969/10000000000) (-287467987/2000000000) hp32 hs32 (by norm_num)
  have hS32 : (-12904103/40000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-118197631/500000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (13754491/500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (1130826149/10000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1206115/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (76419/524288) := rpow_mid 33 (by norm_num) rp125 rp126 h1 h2
  have hx33r : (100228263376299841163/2048000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (24475552930271681/500000000000000) := imul_nn (100228263376299841163/2048000000000000000) (24475552930271681/500000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (649719/131072) (651273/131072) hx33r (by norm_num)
  have hd33 := dtrig _ (2541/512) (777/131072) (by norm_num) hx33
  have hc33r : (2421426073/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536329927/10000000000) := cos_encl2 _ (2541/512) (isub (2421426073/10000000000) (2536329927/10000000000) (imul_nn (2478856221/10000000000) (2478899779/10000000000) pt124.1 hd33.1 (by norm_num)) (imul_nx (-14357537/2500000000) (14357537/2500000000) pt124.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-4851288463/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2418254167/2500000000) := sin_encl2 _ (2541/512) (iadd (-4851288463/5000000000) (-2418254167/2500000000) (imul_py (-968788191/1000000000) (-2421927921/2500000000) pt124.2 hd33.1 (by norm_num)) (imul_px (-1836877/1250000000) (1836877/1250000000) pt124.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (2421426073/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (2536329927/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-4851288463/5000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-2418254167/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (21759557/625000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (184844777/5000000000) := imul_nn (21759557/625000000) (184844777/5000000000) hp33 hc33 (by norm_num)
  have hi33 : (-44194533/312500000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-695393711/5000000000) := imul_px (-44194533/312500000) (-695393711/5000000000) hp33 hs33 (by norm_num)
  have hS33 : (-1438936419/5000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-997131533/5000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-284783809/2500000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (-259961273/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have hL34 := logb34
  have hp34 : (2372615/16777216) ≤ (((34:ℕ)):ℝ)^(-σ) ∧ (((34:ℕ)):ℝ)^(-σ) ≤ (300691/2097152) := rpow_mid 34 (by norm_num) rp128 rp129 h1 h2
  have hx34r : (404336024112904937793/8192000000000000000) ≤ t * Real.log (((34:ℕ)):ℝ) ∧ t * Real.log (((34:ℕ)):ℝ) ≤ (4936904734463891/100000000000000) := imul_nn (404336024112904937793/8192000000000000000) (4936904734463891/100000000000000) hT hL34 (by norm_num)
  have hx34 := ared 7 (5636053/1048576) (5648427/1048576) hx34r (by norm_num)
  have hd34 := dtrig _ (2755/512) (6187/1048576) (by norm_num) hx34
  have hc34r : (768931359/1250000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1248833541/2000000000) := cos_encl2 _ (2755/512) (isub (768931359/1250000000) (1248833541/2000000000) (imul_nn (387359709/625000000) (6197863233/10000000000) pt127.1 hd34.1 (by norm_num)) (imul_nx (-5788059/1250000000) (5788059/1250000000) pt127.2 hd34.2 (by norm_num)) (by norm_num))
  have hs34r : (-492767243/625000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1562199949/2000000000) := sin_encl2 _ (2755/512) (iadd (-492767243/625000000) (-1562199949/2000000000) (imul_py (-7847706121/10000000000) (-980946189/1250000000) pt127.2 hd34.1 (by norm_num)) (imul_px (-36569767/10000000000) (36569767/10000000000) pt127.1 hd34.2 (by norm_num)) (by norm_num))
  have hc34 : (768931359/1250000000) ≤ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((34:ℕ)):ℝ)) ≤ (1248833541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc34r; exact hc34r
  have hs34 : (-492767243/625000000) ≤ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((34:ℕ)):ℝ)) ≤ (-1562199949/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs34r; exact hs34r
  have hr34 : (869931257/10000000000) ≤ rr 34 σ t ∧ rr 34 σ t ≤ (447646387/5000000000) := imul_nn (869931257/10000000000) (447646387/5000000000) hp34 hc34 (by norm_num)
  have hi34 : (-1130452539/10000000000) ≤ ii 34 σ t ∧ ii 34 σ t ≤ (-110462279/1000000000) := imul_px (-1130452539/10000000000) (-110462279/1000000000) hp34 hs34 (by norm_num)
  have hS34 : (-2007941581/10000000000) ≤ SR 34 σ t ∧ SR 34 σ t ≤ (-274742573/2500000000) := SR_step 33 hS33 hr34 (by norm_num)
  have hI34 : (-90783511/400000000) ≤ SI 34 σ t ∧ SI 34 σ t ≤ (-1364584063/10000000000) := SI_step 33 hI33 hi34 (by norm_num)
  have hL35 := logb35
  have hp35 : (1167385/8388608) ≤ (((35:ℕ)):ℝ)^(-σ) ∧ (((35:ℕ)):ℝ)^(-σ) ≤ (2367427/16777216) := rpow_mid 35 (by norm_num) rp131 rp132 h1 h2
  have hx35r : (81531952815665777073/1638400000000000000) ≤ t * Real.log (((35:ℕ)):ℝ) ∧ t * Real.log (((35:ℕ)):ℝ) ≤ (12443718215216113/250000000000000) := imul_nn (81531952815665777073/1638400000000000000) (12443718215216113/250000000000000) hT hL35 (by norm_num)
  have hx35 := ared 7 (3030729/524288) (3036983/524288) hx35r (by norm_num)
  have hd35 := dtrig _ (11851/2048) (3127/524288) (by norm_num) hx35
  have hc35r : (8763675169/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1102582513/1250000000) := cos_encl2 _ (11851/2048) (isub (8763675169/10000000000) (1102582513/1250000000) (imul_nn (1758417889/2000000000) (2198061457/2500000000) pt130.1 hd35.1 (by norm_num)) (imul_nx (-7103569/2500000000) (7103569/2500000000) pt130.2 hd35.2 (by norm_num)) (by norm_num))
  have hs35r : (-2408257347/5000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4711551139/10000000000) := sin_encl2 _ (11851/2048) (iadd (-2408257347/5000000000) (-4711551139/10000000000) (imul_py (-952815057/2000000000) (-1190997637/2500000000) pt130.2 hd35.1 (by norm_num)) (imul_px (-52439409/10000000000) (52439409/10000000000) pt130.1 hd35.2 (by norm_num)) (by norm_num))
  have hc35 : (8763675169/10000000000) ≤ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((35:ℕ)):ℝ)) ≤ (1102582513/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc35r; exact hc35r
  have hs35 : (-2408257347/5000000000) ≤ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((35:ℕ)):ℝ)) ≤ (-4711551139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs35r; exact hs35r
  have hr35 : (1219580523/10000000000) ≤ rr 35 σ t ∧ rr 35 σ t ≤ (62234011/500000000) := imul_nn (1219580523/10000000000) (62234011/500000000) hp35 hc35 (by norm_num)
  have hi35 : (-679656681/10000000000) ≤ ii 35 σ t ∧ ii 35 σ t ≤ (-327837117/5000000000) := imul_px (-679656681/10000000000) (-327837117/5000000000) hp35 hs35 (by norm_num)
  have hS35 : (-394180529/5000000000) ≤ SR 35 σ t ∧ SR 35 σ t ≤ (18213741/1250000000) := SR_step 34 hS34 hr35 (by norm_num)
  have hI35 : (-368655557/1250000000) ≤ SI 35 σ t ∧ SI 35 σ t ≤ (-2020258297/10000000000) := SI_step 34 hI34 hi35 (by norm_num)
  have hL36 := logb36
  have hp36 : (2298571/16777216) ≤ (((36:ℕ)):ℝ)^(-σ) ∧ (((36:ℕ)):ℝ)^(-σ) ≤ (1165489/8388608) := rpow_mid 36 (by norm_num) rp134 rp135 h1 h2
  have hx36r : (410889865002207215421/8192000000000000000) ≤ t * Real.log (((36:ℕ)):ℝ) ∧ t * Real.log (((36:ℕ)):ℝ) ≤ (5016926513839821/100000000000000) := imul_nn (410889865002207215421/8192000000000000000) (5016926513839821/100000000000000) hT hL36 (by norm_num)
  have hx36 := ared 7 (1618779/262144) (1621925/262144) hx36r (by norm_num)
  have hd36 := dtrig _ (12659/2048) (1573/262144) (by norm_num) hx36
  have hc36r : (994170053/1000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4977051703/5000000000) := cos_encl2 _ (12659/2048) (isub (994170053/1000000000) (4977051703/5000000000) (imul_nn (497390621/500000000) (2486997879/2500000000) pt133.1 hd36.1 (by norm_num)) (imul_nx (-611189/1000000000) (611189/1000000000) pt133.2 hd36.2 (by norm_num)) (by norm_num))
  have hs36r : (-134781659/1250000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-958848711/10000000000) := sin_encl2 _ (12659/2048) (iadd (-134781659/1250000000) (-958848711/10000000000) (imul_py (-1018560161/10000000000) (-509270911/5000000000) pt133.2 hd36.1 (by norm_num)) (imul_px (-59693111/10000000000) (59693111/10000000000) pt133.1 hd36.2 (by norm_num)) (by norm_num))
  have hc36 : (994170053/1000000000) ≤ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((36:ℕ)):ℝ)) ≤ (4977051703/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc36r; exact hc36r
  have hs36 : (-134781659/1250000000) ≤ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((36:ℕ)):ℝ)) ≤ (-958848711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs36r; exact hs36r
  have hr36 : (136206773/1000000000) ≤ rr 36 σ t ∧ rr 36 σ t ≤ (1382994417/10000000000) := imul_nn (136206773/1000000000) (1382994417/10000000000) hp36 hc36 (by norm_num)
  have hi36 : (-749047/50000000) ≤ ii 36 σ t ∧ ii 36 σ t ≤ (-65683777/5000000000) := imul_px (-749047/50000000) (-65683777/5000000000) hp36 hs36 (by norm_num)
  have hS36 : (35856667/625000000) ≤ SR 36 σ t ∧ SR 36 σ t ≤ (305740869/2000000000) := SR_step 35 hS35 hr36 (by norm_num)
  have hI36 : (-96845433/312500000) ≤ SI 36 σ t ∧ SI 36 σ t ≤ (-2151625851/10000000000) := SI_step 35 hI35 hi36 (by norm_num)
  have e1 := imul_py (-137344531/2000000000) (-7983711/312500000) hM hS36 (by norm_num)
  have e2 := imul_px (-677918031/156250000) (-30115670373/10000000000) hT hI36 (by norm_num)
  have e3 := icmul (1225860957/250000000) (12446949753/2500000000) (((36:ℕ)):ℝ) (by positivity) hr36 (by norm_num)
  have hPR : (4960961641/10000000000) ≤ PRe 36 σ t ∧ PRe 36 σ t ≤ (19416649887/10000000000) := iadd (4960961641/10000000000) (19416649887/10000000000) (iadd (-44073476639/10000000000) (-242969193/80000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8030002529/10000000000) (2140186083/1000000000) hT hS36 (by norm_num)
  have f2 := imul_nx (479072943/5000000000) (13921531/100000000) hM hI36 (by norm_num)
  have f3 := icmul (-6741423/12500000) (-591153993/1250000000) (((36:ℕ)):ℝ) (by positivity) hi36 (by norm_num)
  have hPI : (11367081373/10000000000) ≤ PIm 36 σ t ∧ PIm 36 σ t ≤ (807401667/312500000) := isub (11367081373/10000000000) (807401667/312500000) (isub (6637849429/10000000000) (159716523/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (141/256) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (13/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-38829189/625000000) (-303272893/5000000000) hM hr36 (by norm_num)
  have u2 := imul_px (-5243329/25000000) (-1838712781/10000000000) hT hi36 (by norm_num)
  have hY := iadd (-84956207/312500000) (-2445258567/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19064458983/10000000000) (9680960919/5000000000) hT hr36 (by norm_num)
  have v2 := imul_nx (58499613/10000000000) (8412149/1250000000) hM hi36 (by norm_num)
  have hYI := isub (18997161791/10000000000) (772136889/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-1245880127/5000000000) (-2452697753/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-981245880127/5000000000) (-1961529954819/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (14215402603/10000000000) (49/32) hT h2s (by norm_num)
  have g1 := imul_py (-8481609837/312500000) (-33396708161/1250000000) hw hr36 (by norm_num)
  have g2 := imul_px (-57348911/2500000000) (-93372133/5000000000) hwi hi36 (by norm_num)
  have hZ := iadd (-67910227607/2500000000) (-133680204777/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (387246823/2000000000) (1058855101/5000000000) hwi hr36 (by norm_num)
  have g4 := imul_nx (12884069613/5000000000) (29399971311/10000000000) hw hi36 (by norm_num)
  have hZI := isub (-6865934299/2500000000) (-739075907/312500000) g3 g4 (by norm_num)
  have hPR2 : (138869813/250000000) ≤ PRe2 36 σ t ∧ PRe2 36 σ t ≤ (20157059363/10000000000) := PRe2_encl 36 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (825898397/5000000000) ≤ PIm2 36 σ t ∧ PIm2 36 σ t ≤ (8141763043/5000000000) := PIm2_encl 36 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (138869813/250000000)^2 ≤ PRe2 36 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (825898397/5000000000)^2 ≤ PIm2 36 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 36 σ t (141/256) (71/128) (14) (1165489/8388608) (138869813/250000000) (825898397/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp36.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt136.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt136.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt136.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt136.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6561143723/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1307695209/2000000000) := imul_px (-6561143723/10000000000) (-1307695209/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1834572937/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-226492999/1250000000) := imul_px (-1834572937/10000000000) (-226492999/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3438856277/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (692304791/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1834572937/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-226492999/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt139.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt139.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt139.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt139.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2564805267/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-637532703/1250000000) := imul_px (-2564805267/5000000000) (-637532703/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (448521057/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (227842147/1250000000) := imul_nn (448521057/2500000000) (227842147/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1690754257/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1638737669/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-40488709/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (337287/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp143 rp144 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt142.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt142.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt142.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt142.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (246399507/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (248450859/625000000) := imul_nn (246399507/625000000) (248450859/625000000) hp4 hc4 (by norm_num)
  have hi4 : (296313931/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2402304483/10000000000) := imul_nn (296313931/1250000000) (2402304483/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (450327571/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (93459043/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2330022739/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2413097667/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp146 rp147 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt145.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt145.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt145.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt145.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-444314427/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3521222127/10000000000) := imul_px (-444314427/1250000000) (-3521222127/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2053278317/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1010648593/5000000000) := imul_px (-2053278317/10000000000) (-1010648593/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1302877561/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-296186513/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (138372211/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (391800481/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt148.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt148.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt148.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt148.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3666129367/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3693430341/10000000000) := imul_nn (3666129367/10000000000) (3693430341/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-10627131/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-60439407/2500000000) := imul_px (-10627131/400000000) (-60439407/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1181625903/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2508684289/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11066147/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (150042853/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt151.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt151.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt151.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt151.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-844181687/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-12936261/78125000) := imul_px (-844181687/5000000000) (-12936261/78125000) hp7 hc7 (by norm_num)
  have hi7 : (1463322661/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2960286801/10000000000) := imul_nn (1463322661/5000000000) (2960286801/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (42180527/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (852842881/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2937711469/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1555164827/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp155 rp156 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt154.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt154.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt154.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt154.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2174739703/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2141002397/10000000000) := imul_px (-2174739703/10000000000) (-2141002397/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-460358063/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2267920663/10000000000) := imul_px (-460358063/2000000000) (-2267920663/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1499851271/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-322039879/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (317960577/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (842408991/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp158 rp159 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt157.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt157.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt157.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt157.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (141984997/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (460990157/2000000000) := imul_nn (141984997/625000000) (460990157/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1867430613/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1834799271/10000000000) := imul_px (-1867430613/10000000000) (-1834799271/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (771908681/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1016791269/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1231509459/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-24809757/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt160.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt160.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt160.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt160.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1929100121/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1962615939/10000000000) := imul_nn (1929100121/10000000000) (1962615939/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1962634077/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1996180837/10000000000) := imul_nn (1962634077/10000000000) (1996180837/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1350504401/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (372425901/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (365562309/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1003790557/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp164 rp165 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt163.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt163.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt163.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt163.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1405029731/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1374284743/10000000000) := imul_px (-1405029731/10000000000) (-1374284743/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (110977783/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1125763797/5000000000) := imul_nn (110977783/500000000) (1125763797/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1295979071/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (321024493/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1475340139/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3255318151/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp167 rp168 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt166.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt166.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt166.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt166.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2470533311/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-122119469/500000000) := imul_px (-2470533311/10000000000) (-122119469/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-32351449/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-98382287/2000000000) := imul_px (-32351449/625000000) (-98382287/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1835241/15625000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-167453383/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1216528547/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (690851679/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp170 rp171 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt169.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt169.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt169.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt169.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-603016113/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-72125371/1250000000) := imul_px (-603016113/10000000000) (-72125371/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2339019509/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-462120447/2000000000) := imul_px (-2339019509/10000000000) (-462120447/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1777570353/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1414269883/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (18807517/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (452804481/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp173 rp174 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt172.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt172.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt172.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt172.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1616299709/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (411862849/2500000000) := imul_nn (1616299709/10000000000) (411862849/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-819326539/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1607514597/10000000000) := imul_px (-819326539/5000000000) (-1607514597/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-40317661/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (233181513/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1544615493/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-288677529/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp176 rp177 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt175.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt175.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt175.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt175.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (270600729/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2191640623/10000000000) := imul_nn (270600729/1250000000) (2191640623/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (388866321/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (41356399/1000000000) := imul_nn (388866321/10000000000) (41356399/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (500883797/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (303102767/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-288937293/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-370573063/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt178.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt178.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt178.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt178.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (245840291/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (253045157/2500000000) := imul_nn (245840291/2500000000) (253045157/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (468618477/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (952233293/5000000000) := imul_nn (468618477/2500000000) (952233293/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (93340511/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (859250691/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (5615037/78125000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (58166023/500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp182 rp183 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt181.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt181.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt181.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt181.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-745496299/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-359490037/5000000000) := imul_px (-745496299/10000000000) (-359490037/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (958755613/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (389177977/2000000000) := imul_nn (958755613/5000000000) (389177977/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2241400053/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (271802269/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1318117981/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (621842069/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt184.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt184.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt184.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt184.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-462654691/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1822024037/10000000000) := imul_px (-462654691/2500000000) (-1822024037/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (781746023/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (808832673/10000000000) := imul_nn (781746023/10000000000) (808832673/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (390781289/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (895998653/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (683596397/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1959021509/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp188 rp189 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt187.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt187.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt187.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt187.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1839467131/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-905882929/5000000000) := imul_px (-1839467131/10000000000) (-905882929/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-337322283/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-324299409/5000000000) := imul_px (-337322283/5000000000) (-324299409/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-724342921/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-183153441/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2743337419/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (16347221/50000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp191 rp192 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt190.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt190.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt190.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt190.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-928031323/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-900860423/10000000000) := imul_px (-928031323/10000000000) (-900860423/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1665037867/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-327316233/2000000000) := imul_px (-1665037867/10000000000) (-327316233/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-475343433/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-454156907/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (33696861/312500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (326572607/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt193.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt193.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt193.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt193.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (311872873/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (334160411/10000000000) := imul_nn (311872873/10000000000) (334160411/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1820355749/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-359106777/2000000000) := imul_px (-1820355749/10000000000) (-359106777/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-516211073/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1482467217/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-742056197/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-3253417/200000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp197 rp198 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt196.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt196.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt196.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt196.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1303406839/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1332202987/10000000000) := imul_nn (1303406839/10000000000) (1332202987/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1225224997/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1196585579/10000000000) := imul_px (-1225224997/10000000000) (-1196585579/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-761437453/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-15026423/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-983640597/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1359256429/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp200 rp201 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt199.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt199.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt199.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt199.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (430317121/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1744718971/10000000000) := imul_nn (430317121/2500000000) (1744718971/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-44412753/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-201472689/10000000000) := imul_px (-44412753/2000000000) (-201472689/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (959831031/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1594454741/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2189344959/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-780364559/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp203 rp204 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364227215334789849701/8192000000000000000) := imul_nn (18207070394057968729/409600000000000000) (364227215334789849701/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (61371/131072) (62789/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (485/1024) (709/131072) (by norm_num) hx24
  have hc24r : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4461922163/5000000000) := cos_encl2 _ (485/1024) (isub (4437184317/5000000000) (4461922163/5000000000) (imul_nn (4449520691/5000000000) (4449585789/5000000000) pt202.1 hd24.1 (by norm_num)) (imul_px (-6168187/2500000000) (6168187/2500000000) pt202.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (921871933/2000000000) := sin_encl2 _ (485/1024) (iadd (4513017409/10000000000) (921871933/2000000000) (imul_nn (4561155171/10000000000) (4561221903/10000000000) pt202.2 hd24.1 (by norm_num)) (imul_px (-24068881/5000000000) (24068881/5000000000) pt202.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4461922163/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (921871933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (187961873/1250000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (38274233/250000000) := imul_nn (187961873/1250000000) (38274233/250000000) hp24 hc24 (by norm_num)
  have hi24 : (382348419/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (790778949/10000000000) := imul_nn (382348419/5000000000) (790778949/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (492705203/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3125424061/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1424648121/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-769950169/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2813847/16777216) := rpow_mid 25 (by norm_num) rp206 rp207 h1 h2
  have hx25r : (2305117450083063703/51200000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368905701660772829093/8192000000000000000) := imul_nn (2305117450083063703/51200000000000000) (368905701660772829093/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1090019/1048576) (1101341/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (535/512) (5661/1048576) (by norm_num) hx25
  have hc25r : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5066387971/10000000000) := cos_encl2 _ (535/512) (isub (310808051/625000000) (5066387971/10000000000) (imul_nn (627452727/1250000000) (5019694971/10000000000) pt205.1 hd25.1 (by norm_num)) (imul_px (-46693/10000000) (46693/10000000) pt205.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8675953323/10000000000) := sin_encl2 _ (535/512) (iadd (107770339/125000000) (8675953323/10000000000) (imul_nn (10810909/12500000) (8648853243/10000000000) pt205.2 hd25.1 (by norm_num)) (imul_px (-338751/125000000) (338751/125000000) pt205.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5066387971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8675953323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (82362847/1000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (212431559/2500000000) := imul_nn (82362847/1000000000) (212431559/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (44622959/312500000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (181889573/1250000000) := imul_nn (44622959/312500000) (181889573/1250000000) hp25 hs25 (by norm_num)
  have hS25 : (657430897/2000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3975150297/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (3286567/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (137033283/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (679617/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (688323/4194304) := rpow_mid 26 (by norm_num) rp209 rp210 h1 h2
  have hx26r : (18665635066319656473/409600000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373400669933131019267/8192000000000000000) := imul_nn (18665635066319656473/409600000000000000) (373400669933131019267/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1664797/1048576) (1676515/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3263/2048) (5859/1048576) (by norm_num) hx26
  have hc26r : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168769837/10000000000) := cos_encl2 _ (3263/2048) (isub (-280496703/10000000000) (-168769837/10000000000) (imul_py (-14039689/625000000) (-56157879/2500000000) pt208.1 hd26.1 (by norm_num)) (imul_px (-55861679/10000000000) (55861679/10000000000) pt208.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998731803/10000000000) := sin_encl2 _ (3263/2048) (iadd (2499016351/2500000000) (9998731803/10000000000) (imul_nn (999732057/1000000000) (9997476637/10000000000) pt208.2 hd26.1 (by norm_num)) (imul_nx (-627583/5000000000) (627583/5000000000) pt208.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-168769837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9998731803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-1438501/312500000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-854573/312500000) := imul_px (-1438501/312500000) (-854573/312500000) hp26 hc26 (by norm_num)
  have hi26 : (1619695659/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (820440897/5000000000) := imul_nn (1619695659/10000000000) (820440897/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3241122453/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3947803961/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (811491113/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2326048209/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1330879/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2696253/16777216) := rpow_mid 27 (by norm_num) rp212 rp213 h1 h2
  have hx27r : (2360231175666673367/51200000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377725975702261280003/8192000000000000000) := imul_nn (2360231175666673367/51200000000000000) (377725975702261280003/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (554687/262144) (557633/262144) hx27r (by norm_num)
  have hd27 := dtrig _ (4345/2048) (1473/262144) (by norm_num) hx27
  have hc27r : (-66018121/125000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037121139/2000000000) := cos_encl2 _ (4345/2048) (isub (-66018121/125000000) (-1037121139/2000000000) (imul_py (-5233568999/10000000000) (-654185797/1250000000) pt211.1 hd27.1 (by norm_num)) (imul_px (-47880681/10000000000) (47880681/10000000000) pt211.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (1061449201/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1710108699/2000000000) := sin_encl2 _ (4345/2048) (iadd (1061449201/1250000000) (1710108699/2000000000) (imul_nn (852100129/1000000000) (8521135813/10000000000) pt211.2 hd27.1 (by norm_num)) (imul_nx (-14703841/5000000000) (14703841/5000000000) pt211.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-66018121/125000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1037121139/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (1061449201/1250000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1710108699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-424388783/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-411356313/5000000000) := imul_px (-424388783/5000000000) (-411356313/5000000000) hp27 hc27 (by norm_num)
  have hi27 : (134721799/1000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (54966041/400000000) := imul_nn (134721799/1000000000) (54966041/400000000) hp27 hs27 (by norm_num)
  have hS27 : (2392344887/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (625018267/2000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (371275027/1250000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1850099617/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-347910559/2500000000) (-211199197/2000000000) hM hS27 (by norm_num)
  have e2 := imul_nn (4154364511/1000000000) (25883101417/5000000000) hT hI27 (by norm_num)
  have e3 := icmul (-11458497141/5000000000) (-11106620451/5000000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (1077188037/625000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (28496965947/10000000000) := iadd (1077188037/625000000) (28496965947/10000000000) (iadd (20076001437/5000000000) (50710206849/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16730644357/5000000000) (2186018937/500000000) hT hS27 (by norm_num)
  have f2 := imul_py (-411936243/2500000000) (-1311064939/10000000000) hM hI27 (by norm_num)
  have f3 := icmul (3637488573/1000000000) (1484083107/400000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-1164862011/5000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (4496618991/5000000000) := isub (-1164862011/5000000000) (4496618991/5000000000) (isub (34772353653/10000000000) (708876933/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (72630099/2000000000) (18898563/500000000) hM hr27 (by norm_num)
  have u2 := imul_nn (3768658137/2000000000) (4806131791/2500000000) hT hi27 (by norm_num)
  have hY := iadd (960322059/500000000) (2450312303/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11874493471/10000000000) (-5753565227/5000000000) hT hr27 (by norm_num)
  have v2 := imul_py (-611926629/10000000000) (-14866761/250000000) hM hi27 (by norm_num)
  have hYI := isub (-11279823031/10000000000) (-435808153/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1959719910771/10000000000) (-1958758757113/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3824520111/2500000000) (8197331429/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (40287389019/2500000000) (166336629591/10000000000) hw hr27 (by norm_num)
  have g2 := imul_nn (1030492459/5000000000) (1126437139/5000000000) hwi hi27 (by norm_num)
  have hZ := iadd (81605270497/5000000000) (168589503869/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-347885551/2500000000) (-1258592393/10000000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-26929511241/1000000000) (-52777500713/2000000000) hw hi27 (by norm_num)
  have hZI := isub (262495961361/10000000000) (268036520017/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7937495617/10000000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (4853520833/2500000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (392805061/1000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (3865105677/2500000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7937495617/10000000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (392805061/1000000000)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 27 σ t (71/128) (143/256) (114607/8192) (2696253/16777216) (7937495617/10000000000) (392805061/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt214.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt214.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt214.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt214.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-655743187/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6535041201/10000000000) := imul_px (-655743187/1000000000) (-6535041201/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1846836909/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-712991/3906250) := imul_px (-1846836909/10000000000) (-712991/3906250) hp2 hs2 (by norm_num)
  have hS2 : (344256813/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3464958799/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1846836909/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-712991/3906250) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt215.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt215.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt215.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt215.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5135374501/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2553400103/5000000000) := imul_px (-5135374501/10000000000) (-2553400103/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (222206849/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (902088259/5000000000) := imul_nn (222206849/1250000000) (902088259/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1692806371/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1641841407/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-69182117/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-10540221/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp143 rp144 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt216.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt216.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt216.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt216.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3930375317/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (495479051/1250000000) := imul_nn (3930375317/10000000000) (495479051/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (2389292169/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2422128549/10000000000) := imul_nn (2389292169/10000000000) (2422128549/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1118784473/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2321991001/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (580027513/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2401048107/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp146 rp147 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt217.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt217.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt217.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt217.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3543676803/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1755037361/5000000000) := imul_px (-3543676803/10000000000) (-1755037361/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-259064621/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2040004761/10000000000) := imul_px (-259064621/1250000000) (-2040004761/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1306107857/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1188083721/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (61898271/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (180521673/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt218.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt218.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt218.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt218.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (183380047/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3694804321/10000000000) := imul_nn (183380047/500000000) (3694804321/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-122107123/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-220092007/10000000000) := imul_px (-122107123/5000000000) (-220092007/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2361493083/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (12533603/50000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1689419/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (140951339/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt219.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt219.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt219.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt219.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-341448433/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-837131881/5000000000) := imul_px (-341448433/2000000000) (-837131881/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2915839021/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (294974793/1000000000) := imul_nn (2915839021/10000000000) (294974793/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (327125459/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (416228419/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2919217859/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3090699269/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp155 rp156 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt220.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt220.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt220.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt220.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-269877157/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2125386639/10000000000) := imul_px (-269877157/1250000000) (-2125386639/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1158226339/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-18261219/80000000) := imul_px (-1158226339/5000000000) (-18261219/80000000) hp8 hs8 (by norm_num)
  have hS8 : (-752383169/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1292929801/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (602765181/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (404023447/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp158 rp159 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt221.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt221.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt221.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt221.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2285219129/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (115924183/500000000) := imul_nn (2285219129/10000000000) (115924183/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-925324481/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-454490557/2500000000) := imul_px (-925324481/5000000000) (-454490557/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (780452791/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1025553859/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1247883781/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-504957667/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt222.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt222.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt222.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt222.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (478747591/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (121726571/625000000) := imul_nn (478747591/2500000000) (121726571/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1977244993/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2009964137/10000000000) := imul_nn (1977244993/10000000000) (2009964137/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (539088631/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (594635799/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (182340303/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1000048803/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp164 rp165 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt223.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt223.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt223.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt223.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-711334669/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-347872679/2500000000) := imul_px (-711334669/5000000000) (-347872679/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (88340031/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1120367251/5000000000) := imul_nn (88340031/400000000) (1120367251/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1272773817/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1581688279/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2937861987/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (648156661/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp167 rp168 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt224.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt224.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt224.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt224.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-308329263/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1219126373/5000000000) := imul_px (-308329263/1250000000) (-1219126373/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-268570121/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-510747387/10000000000) := imul_px (-268570121/5000000000) (-510747387/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1193860287/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-856564467/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (480144349/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1365017959/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp170 rp171 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt225.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt225.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt225.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt225.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-583562129/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-34863821/625000000) := imul_px (-583562129/10000000000) (-34863821/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-2343761961/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2315493003/10000000000) := imul_px (-2343761961/10000000000) (-2315493003/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-111088901/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1414385603/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7119973/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (82908583/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp173 rp174 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt226.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt226.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt226.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt226.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1630345807/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1661809181/10000000000) := imul_nn (1630345807/10000000000) (1661809181/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-25381043/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-159297279/1000000000) := imul_px (-25381043/156250000) (-159297279/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-147076609/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (123711789/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-195928371/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-9427439/80000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp176 rp177 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt227.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt227.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt227.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt227.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2160958117/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2187859097/10000000000) := imul_nn (2160958117/10000000000) (2187859097/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (409178287/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (216815373/5000000000) := imul_nn (409178287/10000000000) (216815373/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (503470377/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (97411307/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1158248681/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-744799129/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt228.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt228.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt228.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt228.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (966104813/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (198858361/2000000000) := imul_nn (966104813/10000000000) (198858361/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (376763831/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (478367431/2500000000) := imul_nn (376763831/2000000000) (478367431/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2979986321/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (42869681/125000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (362785237/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (233734119/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp182 rp183 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt229.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt229.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt229.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt229.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-152713941/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-184171399/2500000000) := imul_px (-152713941/2000000000) (-184171399/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (19105427/100000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1939107733/10000000000) := imul_nn (19105427/100000000) (1939107733/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (277052077/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (673222221/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1318056587/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (388472291/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt230.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt230.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt230.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt230.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1857821753/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1829417249/10000000000) := imul_px (-1857821753/10000000000) (-1829417249/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (382429707/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (197894659/2500000000) := imul_nn (382429707/5000000000) (197894659/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (358594863/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (172694327/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (850243147/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (974839241/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp188 rp189 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt231.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt231.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt231.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt231.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1833336229/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1805465521/10000000000) := imul_px (-1833336229/10000000000) (-1805465521/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-138342517/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-6653473/100000000) := imul_px (-138342517/2000000000) (-6653473/100000000) hp19 hs19 (by norm_num)
  have hS19 : (-737370683/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-470996943/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2709260003/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (50531401/156250000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp191 rp192 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt232.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt232.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt232.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt232.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-911996639/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-884568689/10000000000) := imul_px (-911996639/10000000000) (-884568689/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-41848921/250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1645363103/10000000000) := imul_px (-41848921/250000000) (-1645363103/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-477347601/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-73062503/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1035303163/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1588646561/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt233.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt233.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt233.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt233.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (329216997/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (70419647/2000000000) := imul_nn (329216997/10000000000) (70419647/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-908613209/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1792183521/10000000000) := imul_px (-908613209/5000000000) (-1792183521/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-128595063/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-73723217/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-156384651/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-636053/31250000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp197 rp198 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt234.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt234.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt234.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt234.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1315166941/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (134396567/1000000000) := imul_nn (1315166941/10000000000) (134396567/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-606141047/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1183676541/10000000000) := imul_px (-606141047/5000000000) (-1183676541/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-742354067/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-13049867/1000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1994205349/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1387213501/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp200 rp201 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt235.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt235.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt235.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt235.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (861705531/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (873367109/5000000000) := imul_nn (861705531/5000000000) (873367109/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-40864949/2000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-183652053/10000000000) := imul_px (-40864949/2000000000) (-183652053/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (196211399/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (404058887/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1099265047/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-785432777/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp203 rp204 h1 h2
  have hx24r : (364227215334578743607/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (364227215334578743607/8192000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (502297/1048576) (513511/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (31/64) (5607/1048576) (by norm_num) hx24
  have hc24r : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8874561331/10000000000) := cos_encl2 _ (31/64) (isub (110307941/125000000) (8874561331/10000000000) (imul_nn (1769907009/2000000000) (4424830783/5000000000) pt236.1 hd24.1 (by norm_num)) (imul_px (-4979953/2000000000) (4979953/2000000000) pt236.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1175968709/2500000000) := sin_encl2 _ (31/64) (iadd (2304582761/5000000000) (1175968709/2500000000) (imul_nn (1164121723/2500000000) (2328276733/5000000000) pt236.2 hd24.1 (by norm_num)) (imul_px (-4732137/1000000000) (4732137/1000000000) pt236.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8874561331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1175968709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1495268041/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1522514359/10000000000) := imul_nn (1495268041/10000000000) (1522514359/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (780988413/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (403496957/5000000000) := imul_nn (780988413/10000000000) (403496957/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (619081259/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3138749907/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1417541681/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-19096791/250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2813847/16777216) := rpow_mid 25 (by norm_num) rp206 rp207 h1 h2
  have hx25r : (46113212707570201049/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (46113212707570201049/1024000000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1101143/1048576) (1112745/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1081/1024) (5801/1048576) (by norm_num) hx25
  have hc25r : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974642827/10000000000) := cos_encl2 _ (1081/1024) (isub (4878280849/10000000000) (4974642827/10000000000) (imul_nn (2463212071/5000000000) (2463249767/5000000000) pt237.1 hd25.1 (by norm_num)) (imul_px (-48143293/10000000000) (48143293/10000000000) pt237.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10911913/12500000) := sin_encl2 _ (1081/1024) (iadd (2168721957/2500000000) (10911913/12500000) (imul_nn (135970977/156250000) (87022757/100000000) pt237.2 hd25.1 (by norm_num)) (imul_px (-272547/100000000) (272547/100000000) pt237.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4974642827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (10911913/12500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (403976323/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (208584723/2500000000) := imul_nn (403976323/5000000000) (208584723/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (287351171/2000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1464102443/10000000000) := imul_nn (287351171/2000000000) (1464102443/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1642138841/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3973088799/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (9607087/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (700230803/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (679617/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (688323/4194304) := rpow_mid 26 (by norm_num) rp209 rp210 h1 h2
  have hx26r : (373400669932919683959/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186744319269828811777/4096000000000000000) := imul_nn (373400669932919683959/8192000000000000000) (186744319269828811777/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1676065/1048576) (1687775/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3285/2048) (5855/1048576) (by norm_num) hx26
  have hc26r : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-138101371/5000000000) := cos_encl2 _ (3285/2048) (isub (-387821613/10000000000) (-138101371/5000000000) (imul_py (-166007383/5000000000) (-332009589/10000000000) pt238.1 hd26.1 (by norm_num)) (imul_px (-55806847/10000000000) (55806847/10000000000) pt238.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998170341/5000000000) := sin_encl2 _ (3285/2048) (iadd (999247709/1000000000) (4998170341/5000000000) (imul_nn (4997165491/5000000000) (999448679/1000000000) pt238.2 hd26.1 (by norm_num)) (imul_nx (-463473/2500000000) (463473/2500000000) pt238.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-138101371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998170341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-31822507/5000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-44754047/10000000000) := imul_px (-31822507/5000000000) (-44754047/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (202389279/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (164048939/1000000000) := imul_nn (202389279/1250000000) (164048939/1000000000) hp26 hs26 (by norm_num)
  have hS26 : (805158167/2500000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (122760461/312500000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (819164203/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2340720193/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1330879/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2696253/16777216) := rpow_mid 27 (by norm_num) rp212 rp213 h1 h2
  have hx27r : (47215746962756228761/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188907481648821710593/4096000000000000000) := imul_nn (47215746962756228761/1024000000000000000) (188907481648821710593/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1115069/524288) (1120835/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4367/2048) (2883/524288) (by norm_num) hx27
  have hc27r : (-1342836457/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10556351/20000000) := cos_encl2 _ (4367/2048) (isub (-1342836457/2500000000) (-10556351/20000000) (imul_py (-5324800917/10000000000) (-5324720411/10000000000) pt239.1 hd27.1 (by norm_num)) (imul_px (-46544911/10000000000) (46544911/10000000000) pt239.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (337400673/400000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8493705747/10000000000) := sin_encl2 _ (4367/2048) (iadd (337400673/400000000) (8493705747/10000000000) (imul_nn (8464297299/10000000000) (8464425273/10000000000) pt239.2 hd27.1 (by norm_num)) (imul_nx (-14640237/5000000000) (14640237/5000000000) pt239.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1342836457/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-10556351/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (337400673/400000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8493705747/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-6743943/78125000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-209349779/2500000000) := imul_px (-6743943/78125000) (-209349779/2500000000) hp27 hc27 (by norm_num)
  have hi27 : (267648381/2000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (341254169/2500000000) := imul_nn (267648381/2000000000) (341254169/2500000000) hp27 hs27 (by norm_num)
  have hS27 : (589351991/2500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (772733909/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2976570311/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3705736869/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2608231/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (330301/2097152) := rpow_mid 28 (by norm_num) rp241 rp242 h1 h2
  have hx28r : (190946981148770593303/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (23873995738720469121/512000000000000000) := imul_nn (190946981148770593303/4096000000000000000) (23873995738720469121/512000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (345455/131072) (346897/131072) hx28r (by norm_num)
  have hd28 := dtrig _ (5409/2048) (721/131072) (by norm_num) hx28
  have hc28r : (-351996869/400000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2186749573/2500000000) := cos_encl2 _ (5409/2048) (isub (-351996869/400000000) (-2186749573/2500000000) (imul_py (-4386763189/5000000000) (-8773393639/10000000000) pt240.1 hd28.1 (by norm_num)) (imul_px (-26395347/10000000000) (26395347/10000000000) pt240.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (593765971/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4846723081/10000000000) := sin_encl2 _ (5409/2048) (iadd (593765971/1250000000) (4846723081/10000000000) (imul_nn (38387113/80000000) (1199615431/2500000000) pt240.2 hd28.1 (by norm_num)) (imul_nx (-48261357/10000000000) (48261357/10000000000) pt240.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-351996869/400000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-2186749573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (593765971/1250000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (4846723081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-692992913/5000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-169978977/1250000000) := imul_px (-692992913/5000000000) (-169978977/1250000000) hp28 hc28 (by norm_num)
  have hi28 : (738467603/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (763357869/10000000000) := imul_nn (738467603/10000000000) (763357869/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (485711069/5000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (86555191/500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1857518957/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (2234547369/5000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have e1 := imul_py (-77088217/1000000000) (-428791803/10000000000) hM hS28 (by norm_num)
  have e2 := imul_nn (51973797633/10000000000) (7817233371/1250000000) hT hI28 (by norm_num)
  have e3 := icmul (-4850950391/1250000000) (-1189852839/312500000) (((28:ℕ)):ℝ) (by positivity) hr28 (by norm_num)
  have hPR : (2479062467/2000000000) ≤ PRe 28 σ t ∧ PRe 28 σ t ≤ (24033784317/10000000000) := iadd (2479062467/2000000000) (24033784317/10000000000) (iadd (51202915463/10000000000) (12421815033/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2718060961/2000000000) (6056010599/2500000000) hT hS28 (by norm_num)
  have f2 := imul_py (-1990143751/10000000000) (-819920477/5000000000) hM hI28 (by norm_num)
  have f3 := icmul (5169273221/2500000000) (5343505083/2500000000) (((28:ℕ)):ℝ) (by positivity) hi28 (by norm_num)
  have hPI : (-6143874573/10000000000) ≤ PIm 28 σ t ∧ PIm 28 σ t ≤ (5537093263/10000000000) := isub (-6143874573/10000000000) (5537093263/10000000000) (isub (15230145759/10000000000) (26214186147/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (300119131/5000000000) (308598407/5000000000) hM hr28 (by norm_num)
  have u2 := imul_nn (10331244699/10000000000) (5340989133/5000000000) hT hi28 (by norm_num)
  have hY := iadd (10931482961/10000000000) (282479377/250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19394665427/10000000000) (-19024199821/10000000000) hT hr28 (by norm_num)
  have v2 := imul_py (-169966401/5000000000) (-65192843/2000000000) hM hi28 (by norm_num)
  have hYI := isub (-4767175303/2500000000) (-18684267019/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-980321109593/5000000000) (-1959680848269/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15301685333/10000000000) (16398525239/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (66620909167/2500000000) (54348446513/2000000000) hw hr28 (by norm_num)
  have g2 := imul_nn (70623743/625000000) (1251794329/10000000000) hwi hi28 (by norm_num)
  have hZ := iadd (66903404139/2500000000) (136497013447/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-454562471/2000000000) (-416154371/2000000000) hwi hr28 (by norm_num)
  have g4 := imul_py (-149667166631/10000000000) (-72358040933/5000000000) hw hi28 (by norm_num)
  have hZI := isub (142443269511/10000000000) (18448299347/1250000000) g3 g4 (by norm_num)
  have hPR2 : (7542193891/10000000000) ≤ PRe2 28 σ t ∧ PRe2 28 σ t ≤ (969026253/500000000) := PRe2_encl 28 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1811098619/5000000000) ≤ PIm2 28 σ t ∧ PIm2 28 σ t ≤ (3877672273/2500000000) := PIm2_encl 28 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7542193891/10000000000)^2 ≤ PRe2 28 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1811098619/5000000000)^2 ≤ PIm2 28 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 28 σ t (71/128) (143/256) (57317/4096) (330301/2097152) (7542193891/10000000000) (1811098619/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp28.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28645/2048) ≤ t) (h4 : t ≤ (114607/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28645/2048) ≤ t ∧ t ≤ (114607/8192) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp243 rp244 h1 h2
  have hx2r : (1985520098711295603/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39719759461267751119/4096000000000000000) := imul_nn (1985520098711295603/204800000000000000) (39719759461267751119/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (447183/131072) (447537/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3495/1024) (177/131072) (by norm_num) hx2
  have hc2r : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9630084997/10000000000) := cos_encl2 _ (3495/1024) (isub (-4818668271/5000000000) (-9630084997/10000000000) (imul_py (-4816857581/5000000000) (-9633706377/10000000000) pt136.1 hd2.1 (by norm_num)) (imul_nx (-181069/500000000) (181069/500000000) pt136.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133434569/500000000) := sin_encl2 _ (3495/1024) (iadd (-2694712621/10000000000) (-133434569/500000000) (imul_py (-335212903/1250000000) (-2681700777/10000000000) pt136.2 hd2.1 (by norm_num)) (imul_nx (-13009397/10000000000) (13009397/10000000000) pt136.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4818668271/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9630084997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2694712621/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133434569/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1635850613/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6520796339/10000000000) := imul_px (-1635850613/2500000000) (-6520796339/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1829612269/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-451761147/2500000000) := imul_px (-1829612269/10000000000) (-451761147/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (864149387/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3479203661/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1829612269/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-451761147/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp245 rp246 h1 h2
  have hx3r : (3146974900887131381/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125908658567487968393/8192000000000000000) := imul_nn (3146974900887131381/204800000000000000) (125908658567487968393/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2935715/1048576) (2939997/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2869/1024) (2141/1048576) (by norm_num) hx3
  have hc3r : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9421271641/10000000000) := cos_encl2 _ (2869/1024) (isub (-9434903327/10000000000) (-9421271641/10000000000) (imul_py (-9428097311/10000000000) (-9428077657/10000000000) pt139.1 hd3.1 (by norm_num)) (imul_px (-13293/19531250) (13293/19531250) pt139.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (83814107/250000000) := sin_encl2 _ (2869/1024) (iadd (828514109/2500000000) (83814107/250000000) (imul_nn (3333306883/10000000000) (3333313833/10000000000) pt139.2 hd3.1 (by norm_num)) (imul_nx (-19250447/10000000000) (19250447/10000000000) pt139.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9434903327/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9421271641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (828514109/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (83814107/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5107644031/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-12696053/25000000) := imul_px (-5107644031/10000000000) (-12696053/25000000) hp3 hc3 (by norm_num)
  have hi3 : (1786401571/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1814931679/10000000000) := imul_nn (1786401571/10000000000) (1814931679/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1651046483/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1599217539/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-21605349/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7887091/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp247 rp248 h1 h2
  have hx4r : (3971040197425255191/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7943951892248461673/409600000000000000) := imul_nn (3971040197425255191/204800000000000000) (7943951892248461673/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (283167/524288) (285665/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1111/2048) (1249/524288) (by norm_num) hx4
  have hc4r : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1715321251/2000000000) := cos_encl2 _ (1111/2048) (isub (8551984357/10000000000) (1715321251/2000000000) (imul_nn (4282141577/5000000000) (4282153729/5000000000) pt142.1 hd4.1 (by norm_num)) (imul_px (-12298797/10000000000) (12298797/10000000000) pt142.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (64787773/125000000) := sin_encl2 _ (1111/2048) (iadd (5142202057/10000000000) (64787773/125000000) (imul_nn (5162604623/10000000000) (2581309637/5000000000) pt142.2 hd4.1 (by norm_num)) (imul_px (-10201283/5000000000) (10201283/5000000000) pt142.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8551984357/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1715321251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5142202057/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (64787773/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1960550433/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1976872577/5000000000) := imul_nn (1960550433/5000000000) (1976872577/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1178854643/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2389330567/10000000000) := imul_nn (1178854643/5000000000) (2389330567/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2270054383/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (470905523/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (578624647/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1198608829/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp249 rp250 h1 h2
  have hx5r : (9220469800329613743/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18445285083043689893/819200000000000000) := imul_nn (9220469800329613743/409600000000000000) (18445285083043689893/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (479901/131072) (480611/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (469/128) (355/131072) (by norm_num) hx5
  have hc5r : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8652345691/10000000000) := cos_encl2 _ (469/128) (isub (-8679408851/10000000000) (-8652345691/10000000000) (imul_py (-2166473291/2500000000) (-4332930689/5000000000) pt145.1 hd5.1 (by norm_num)) (imul_nx (-13515687/10000000000) (13515687/10000000000) pt145.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4966730689/10000000000) := sin_encl2 _ (469/128) (iadd (-1253422753/2500000000) (-4966730689/10000000000) (imul_py (-4990220003/10000000000) (-2495100849/5000000000) pt145.2 hd5.1 (by norm_num)) (imul_nx (-23471009/10000000000) (23471009/10000000000) pt145.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8679408851/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8652345691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1253422753/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4966730689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3532238537/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-109348561/312500000) := imul_px (-3532238537/10000000000) (-109348561/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-2040409999/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2008629329/10000000000) := imul_px (-2040409999/10000000000) (-2008629329/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-631092077/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1144626337/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (274088589/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (388588329/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp251 rp252 h1 h2
  have hx6r : (10264989999202176209/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41069635497984339923/1638400000000000000) := imul_nn (10264989999202176209/409600000000000000) (41069635497984339923/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6513069/1048576) (6519379/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12727/2048) (3155/1048576) (by norm_num) hx6
  have hc6r : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1995678193/2000000000) := cos_encl2 _ (12727/2048) (isub (9974207111/10000000000) (1995678193/2000000000) (imul_nn (4988138229/5000000000) (4988160809/5000000000) pt148.1 hd6.1 (by norm_num)) (imul_nx (-2069347/10000000000) (2069347/10000000000) pt148.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-657734743/10000000000) := sin_encl2 _ (12727/2048) (iadd (-35888611/500000000) (-657734743/10000000000) (imul_py (-687755039/10000000000) (-171937981/2500000000) pt148.2 hd6.1 (by norm_num)) (imul_px (-30017181/10000000000) (30017181/10000000000) pt148.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9974207111/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1995678193/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35888611/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-657734743/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (910139883/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3667670163/10000000000) := imul_nn (910139883/2500000000) (3667670163/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-263825277/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-120035731/5000000000) := imul_px (-263825277/10000000000) (-120035731/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1189187689/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1261521913/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (641457/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (148516867/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp253 rp254 h1 h2
  have hx7r : (11148119243932537291/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55753731113221092957/2048000000000000000) := imul_nn (11148119243932537291/409600000000000000) (55753731113221092957/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2185273/1048576) (2192327/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4275/2048) (3527/1048576) (by norm_num) hx7
  have hc7r : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1227511159/2500000000) := cos_encl2 _ (4275/2048) (isub (-993713157/2000000000) (-1227511159/2500000000) (imul_py (-2469659591/5000000000) (-4939291239/10000000000) pt151.1 hd7.1 (by norm_num)) (imul_px (-29246603/10000000000) (29246603/10000000000) pt151.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8711619751/10000000000) := sin_encl2 _ (4275/2048) (iadd (216958567/250000000) (8711619751/10000000000) (imul_nn (8694956621/10000000000) (869500581/1000000000) pt151.2 hd7.1 (by norm_num)) (imul_nx (-16613941/10000000000) (16613941/10000000000) pt151.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-993713157/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1227511159/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (216958567/250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8711619751/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1675578299/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1643302913/10000000000) := imul_px (-1675578299/10000000000) (-1643302913/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (363060493/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2937870129/10000000000) := imul_nn (363060493/1250000000) (2937870129/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (702797079/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (879740913/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (364343407/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (771596749/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp255 rp256 h1 h2
  have hx8r : (11913120592278423829/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238318556767403079289/8192000000000000000) := imul_nn (11913120592278423829/409600000000000000) (238318556767403079289/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1035999/262144) (1037857/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8101/2048) (929/262144) (by norm_num) hx8
  have hc8r : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-213760653/312500000) := cos_encl2 _ (8101/2048) (isub (-6891913161/10000000000) (-213760653/312500000) (imul_py (-6866148587/10000000000) (-686610547/1000000000) pt154.1 hd8.1 (by norm_num)) (imul_nx (-12882287/5000000000) (12882287/5000000000) pt154.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-226432349/312500000) := sin_encl2 _ (8101/2048) (iadd (-1823636519/2500000000) (-226432349/312500000) (imul_py (-7270213449/10000000000) (-1454033559/2000000000) pt154.2 hd8.1 (by norm_num)) (imul_nx (-24332627/10000000000) (24332627/10000000000) pt154.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-6891913161/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-213760653/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1823636519/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-226432349/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2157146387/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1061840901/5000000000) := imul_px (-2157146387/10000000000) (-1061840901/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2283169179/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1124786653/5000000000) := imul_px (-2283169179/10000000000) (-1124786653/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-363587327/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1243940889/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (631578077/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (83681369/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp257 rp258 h1 h2
  have hx9r : (3146974900888460509/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251817317134874280377/8192000000000000000) := imul_nn (3146974900888460509/102400000000000000) (251817317134874280377/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5871367/1048576) (5879033/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11475/2048) (3833/1048576) (by norm_num) hx9
  have hc9r : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (779772343/1000000000) := cos_encl2 _ (11475/2048) (isub (7751692281/10000000000) (779772343/1000000000) (imul_nn (7774681883/10000000000) (1943683457/2500000000) pt157.1 hd9.1 (by norm_num)) (imul_nx (-11494801/5000000000) (11494801/5000000000) pt157.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6260696399/10000000000) := sin_encl2 _ (11475/2048) (iadd (-6317578467/10000000000) (-6260696399/10000000000) (imul_py (-6289158443/10000000000) (-6289116423/10000000000) pt157.2 hd9.1 (by norm_num)) (imul_px (-3552503/1250000000) (3552503/1250000000) pt157.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7751692281/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (779772343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-6317578467/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6260696399/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2252344701/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (285656557/1250000000) := imul_nn (2252344701/10000000000) (285656557/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-925735687/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-909559219/5000000000) := imul_px (-925735687/5000000000) (-909559219/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (797995393/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1041311567/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1219893297/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-245576187/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp259 rp260 h1 h2
  have hx10r : (1319150999775752719/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (131946184876435429683/4096000000000000000) := imul_nn (1319150999775752719/40960000000000000) (131946184876435429683/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (828275/1048576) (836749/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (813/1024) (4237/1048576) (by norm_num) hx10
  have hc10r : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7039188151/10000000000) := cos_encl2 _ (813/1024) (isub (6981500207/10000000000) (7039188151/10000000000) (imul_nn (7010315563/10000000000) (1402074559/2000000000) pt160.1 hd10.1 (by norm_num)) (imul_px (-7203839/2500000000) (7203839/2500000000) pt160.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3579786603/5000000000) := sin_encl2 _ (813/1024) (iadd (1420572221/2000000000) (3579786603/5000000000) (imul_nn (3565594023/5000000000) (1426249253/2000000000) pt160.2 hd10.1 (by norm_num)) (imul_px (-28326941/10000000000) (28326941/10000000000) pt160.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6981500207/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (7039188151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1420572221/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3579786603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1911826571/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1945042321/10000000000) := imul_nn (1911826571/10000000000) (1945042321/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (972530129/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (123644167/625000000) := imul_nn (972530129/5000000000) (123644167/625000000) hp10 hs10 (by norm_num)
  have hS10 : (677455491/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (93323559/312500000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (725166961/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (249000481/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp261 rp262 h1 h2
  have hx11r : (6868771008928249693/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274815583529705134641/8192000000000000000) := imul_nn (6868771008928249693/204800000000000000) (274815583529705134641/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2226117/1048576) (2234427/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1089/512) (4155/1048576) (by norm_num) hx11
  have hc11r : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5245566389/10000000000) := cos_encl2 _ (1089/512) (isub (-5312914379/10000000000) (-5245566389/10000000000) (imul_py (-1319815277/2500000000) (-263960983/500000000) pt163.1 hd11.1 (by norm_num)) (imul_px (-33653271/10000000000) (33653271/10000000000) pt163.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (16628559/19531250) := sin_encl2 _ (1089/512) (iadd (8471917209/10000000000) (16628559/19531250) (imul_nn (849283637/1000000000) (8492903047/10000000000) pt163.2 hd11.1 (by norm_num)) (imul_nx (-20919161/10000000000) (20919161/10000000000) pt163.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5312914379/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-5245566389/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8471917209/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (16628559/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-347982703/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-340368061/2500000000) := imul_px (-347982703/2500000000) (-340368061/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1099431337/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (27881711/125000000) := imul_nn (1099431337/5000000000) (27881711/125000000) hp11 hs11 (by norm_num)
  have hS11 : (82368197/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (406220411/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (584805927/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (806634701/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp263 rp264 h1 h2
  have hx12r : (14236030196630083927/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284787696412355660051/8192000000000000000) := imul_nn (14236030196630083927/409600000000000000) (284787696412355660051/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3502247/1048576) (3511129/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6849/2048) (4441/1048576) (by norm_num) hx12
  have hc12r : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-305836363/312500000) := cos_encl2 _ (6849/2048) (isub (-49019497/50000000) (-305836363/312500000) (imul_py (-1959075087/2000000000) (-9795287581/10000000000) pt166.1 hd12.1 (by norm_num)) (imul_nx (-1704793/2000000000) (1704793/2000000000) pt166.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971111149/10000000000) := sin_encl2 _ (6849/2048) (iadd (-82164051/400000000) (-1971111149/10000000000) (imul_py (-1006307619/5000000000) (-1006298593/5000000000) pt166.2 hd12.1 (by norm_num)) (imul_nx (-41486037/10000000000) (41486037/10000000000) pt166.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-49019497/50000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-305836363/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-82164051/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1971111149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2446668717/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-483759383/2000000000) := imul_px (-2446668717/10000000000) (-483759383/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-512623103/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-19486391/400000000) := imul_px (-512623103/10000000000) (-19486391/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-225755513/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-793915271/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (602851633/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2739379029/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp265 rp266 h1 h2
  have hx13r : (14694594868891771671/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29396115101069671501/819200000000000000) := imul_nn (14694594868891771671/409600000000000000) (29396115101069671501/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1169043/262144) (1171309/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4571/1024) (1133/262144) (by norm_num) hx13
  have hc13r : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-302224841/1250000000) := cos_encl2 _ (4571/1024) (isub (-2501607023/10000000000) (-302224841/1250000000) (imul_py (-2459714363/10000000000) (-614922847/2500000000) pt169.1 hd13.1 (by norm_num)) (imul_nx (-2094633/500000000) (2094633/500000000) pt169.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4841024613/5000000000) := sin_encl2 _ (4571/1024) (iadd (-9703401787/10000000000) (-4841024613/5000000000) (imul_py (-9692770773/10000000000) (-121158503/125000000) pt169.2 hd13.1 (by norm_num)) (imul_nx (-5315507/5000000000) (5315507/5000000000) pt169.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2501607023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-302224841/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9703401787/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4841024613/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-597004401/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-35703171/625000000) := imul_px (-597004401/10000000000) (-35703171/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-18525607/80000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-571891871/2500000000) := imul_px (-18525607/80000000) (-571891871/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-862890983/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1365166007/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (95705657/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (90362309/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp267 rp268 h1 h2
  have hx14r : (188989493017005491/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37806805421914791533/1024000000000000000) := imul_nn (188989493017005491/5120000000000000) (37806805421914791533/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5763057/1048576) (5772303/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11265/2048) (4623/1048576) (by norm_num) hx14
  have hc14r : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7121232779/10000000000) := cos_encl2 _ (11265/2048) (isub (7058982151/10000000000) (7121232779/10000000000) (imul_nn (709007301/1000000000) (44313387/62500000) pt172.1 hd14.1 (by norm_num)) (imul_nx (-31090859/10000000000) (31090859/10000000000) pt172.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7020614299/10000000000) := sin_encl2 _ (11265/2048) (iadd (-708320139/1000000000) (-7020614299/10000000000) (imul_py (-3525971057/5000000000) (-282074943/400000000) pt172.2 hd14.1 (by norm_num)) (imul_px (-7814819/2500000000) (7814819/2500000000) pt172.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (7058982151/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (7121232779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-708320139/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-7020614299/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (799861537/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1630555399/10000000000) := imul_nn (799861537/5000000000) (1630555399/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-405461829/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-795514031/5000000000) := imul_px (-405461829/2500000000) (-795514031/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-31514723/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (16586837/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1526141659/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1139216517/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp269 rp270 h1 h2
  have hx15r : (15514419602109181559/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212349646085247813/32000000000000000) := imul_nn (15514419602109181559/409600000000000000) (1212349646085247813/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (93027/524288) (97949/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (373/2048) (2461/524288) (by norm_num) hx15
  have hc15r : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9843105183/10000000000) := cos_encl2 _ (373/2048) (isub (4912996499/5000000000) (9843105183/10000000000) (imul_nn (9834494917/10000000000) (38416419/39062500) pt175.1 hd15.1 (by norm_num)) (imul_px (-8501919/10000000000) (8501919/10000000000) pt175.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1857400253/10000000000) := sin_encl2 _ (373/2048) (iadd (220631667/1250000000) (1857400253/10000000000) (imul_nn (1811216817/10000000000) (452809193/2500000000) pt175.2 hd15.1 (by norm_num)) (imul_px (-46163481/10000000000) (46163481/10000000000) pt175.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4912996499/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9843105183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (220631667/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1857400253/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (535506649/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (271072353/1250000000) := imul_nn (535506649/2500000000) (271072353/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (6012101/156250000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (204606107/5000000000) := imul_nn (6012101/156250000) (204606107/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (251995963/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (304246027/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-228273439/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-730004303/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp271 rp272 h1 h2
  have hx16r : (7942080394853162909/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79439518922459288583/2048000000000000000) := imul_nn (7942080394853162909/204800000000000000) (79439518922459288583/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1132669/1048576) (1142659/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1111/1024) (4995/1048576) (by norm_num) hx16
  have hc16r : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1177899071/2500000000) := cos_encl2 _ (1111/1024) (isub (4627295629/10000000000) (1177899071/2500000000) (imul_nn (2334709733/5000000000) (4669472447/10000000000) pt178.1 hd16.1 (by norm_num)) (imul_px (-42123837/10000000000) (42123837/10000000000) pt178.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (277034227/312500000) := sin_encl2 _ (1111/1024) (iadd (34455109/39062500) (277034227/312500000) (imul_nn (4421375709/5000000000) (35371407/40000000) pt178.2 hd16.1 (by norm_num)) (imul_px (-11121757/5000000000) (11121757/5000000000) pt178.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4627295629/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1177899071/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (34455109/39062500) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (277034227/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (97276847/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1001277567/10000000000) := imul_nn (97276847/1000000000) (1001277567/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1854282213/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1883951951/10000000000) := imul_nn (1854282213/10000000000) (1883951951/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1494368087/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3435245783/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (356457509/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1126902/9765625) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp273 rp274 h1 h2
  have hx17r : (4057869812023169051/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324706081722353320377/8192000000000000000) := imul_nn (4057869812023169051/102400000000000000) (324706081722353320377/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2022013/1048576) (2032003/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3959/2048) (4995/1048576) (by norm_num) hx17
  have hc17r : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69995207/200000000) := cos_encl2 _ (3959/2048) (isub (-3588887651/10000000000) (-69995207/200000000) (imul_py (-886086027/2500000000) (-3544303893/10000000000) pt181.1 hd17.1 (by norm_num)) (imul_px (-44543543/10000000000) (44543543/10000000000) pt181.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (936769263/1000000000) := sin_encl2 _ (3959/2048) (iadd (9333818837/10000000000) (936769263/1000000000) (imul_nn (4675351343/5000000000) (9350808781/10000000000) pt181.2 hd17.1 (by norm_num)) (imul_nx (-16883849/10000000000) (16883849/10000000000) pt181.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3588887651/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-69995207/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9333818837/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (936769263/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-147458237/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-711066967/10000000000) := imul_px (-147458237/2000000000) (-711066967/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (237050883/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (481118237/2500000000) := imul_nn (237050883/1250000000) (481118237/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2251444989/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (21282647/78125000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1304661041/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (769605149/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp275 rp276 h1 h2
  have hx18r : (2069867475122717287/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16562841802865417771/409600000000000000) := imul_nn (2069867475122717287/51200000000000000) (16562841802865417771/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2860497/1048576) (2870831/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5597/2048) (5167/1048576) (by norm_num) hx18
  have hc18r : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156758089/10000000000) := cos_encl2 _ (5597/2048) (isub (-2299008603/2500000000) (-9156758089/10000000000) (imul_py (-2294112989/2500000000) (-1835268109/2000000000) pt184.1 hd18.1 (by norm_num)) (imul_px (-2447807/1250000000) (2447807/1250000000) pt184.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4019224941/10000000000) := sin_encl2 _ (5597/2048) (iadd (982185069/2500000000) (4019224941/10000000000) (imul_nn (993489621/2500000000) (3974006733/10000000000) pt184.2 hd18.1 (by norm_num)) (imul_nx (-1413069/312500000) (1413069/312500000) pt184.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2299008603/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9156758089/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (982185069/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4019224941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-914921017/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-450392001/2500000000) := imul_px (-914921017/5000000000) (-450392001/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (772969287/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (399875991/5000000000) := imul_nn (772969287/10000000000) (399875991/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (84320591/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (230652703/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3382291369/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1939086289/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp277 rp278 h1 h2
  have hx19r : (16868690911639143771/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42181664760678859619/1024000000000000000) := imul_nn (16868690911639143771/409600000000000000) (42181664760678859619/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (913365/262144) (916011/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3573/1024) (1323/262144) (by norm_num) hx19
  have hc19r : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58652457/62500000) := cos_encl2 _ (3573/1024) (isub (-9418902417/10000000000) (-58652457/62500000) (imul_py (-2350426909/2500000000) (-9401587901/10000000000) pt187.1 hd19.1 (by norm_num)) (imul_nx (-17194781/10000000000) (17194781/10000000000) pt187.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-167977177/500000000) := sin_encl2 _ (3573/1024) (iadd (-690896969/2000000000) (-167977177/500000000) (imul_py (-212939743/625000000) (-3406992497/10000000000) pt187.2 hd19.1 (by norm_num)) (imul_nx (-47448957/10000000000) (47448957/10000000000) pt187.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9418902417/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-58652457/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-690896969/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-167977177/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-909215543/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-27985107/156250000) := imul_px (-909215543/5000000000) (-27985107/156250000) hp19 hc19 (by norm_num)
  have hi19 : (-666929367/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-128236313/2000000000) := imul_px (-666929367/10000000000) (-128236313/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1396828131/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-217109009/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1357681001/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3236991013/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp279 rp280 h1 h2
  have hx20r : (17162550195185417721/409600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343331888675304934409/8192000000000000000) := imul_nn (17162550195185417721/409600000000000000) (343331888675304934409/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4405653/1048576) (4416107/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8615/2048) (5227/1048576) (by norm_num) hx20
  have hc20r : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4801810779/10000000000) := cos_encl2 _ (8615/2048) (isub (-977816503/2000000000) (-4801810779/10000000000) (imul_py (-4845476749/10000000000) (-969083309/2000000000) pt190.1 hd20.1 (by norm_num)) (imul_nx (-21802883/5000000000) (21802883/5000000000) pt190.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8723385857/10000000000) := sin_encl2 _ (8615/2048) (iadd (-8771802549/10000000000) (-8723385857/10000000000) (imul_py (-4373824273/5000000000) (-437376993/500000000) pt190.2 hd20.1 (by norm_num)) (imul_nx (-24154003/10000000000) (24154003/10000000000) pt190.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-977816503/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4801810779/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8771802549/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8723385857/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-917234799/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-890379977/10000000000) := imul_px (-917234799/10000000000) (-890379977/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-822833581/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1617541477/10000000000) := imul_px (-822833581/5000000000) (-1617541477/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-231406293/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1758816013/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (26742371/250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (25303899/156250000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp281 rp282 h1 h2
  have hx21r : (17442069045712093649/409600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2180772393876694639/51200000000000000) := imul_nn (17442069045712093649/409600000000000000) (2180772393876694639/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1280327/262144) (1283001/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (10013/2048) (1337/262144) (by norm_num) hx21
  have hc21r : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (904363793/5000000000) := cos_encl2 _ (10013/2048) (isub (1708289291/10000000000) (904363793/5000000000) (imul_nn (879248501/5000000000) (14068159/80000000) pt193.1 hd21.1 (by norm_num)) (imul_nx (-50207711/10000000000) (50207711/10000000000) pt193.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1967013851/2000000000) := sin_encl2 _ (10013/2048) (iadd (-2463283769/2500000000) (-1967013851/2000000000) (imul_py (-1230520773/1250000000) (-9844038147/10000000000) pt193.2 hd21.1 (by norm_num)) (imul_px (-2242223/2500000000) (2242223/2500000000) pt193.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1708289291/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (904363793/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2463283769/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1967013851/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (308185899/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (165104937/5000000000) := imul_nn (308185899/10000000000) (165104937/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1798834999/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-177430701/1000000000) := imul_px (-1798834999/10000000000) (-177430701/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2005877031/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1428606139/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-729140159/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-77428737/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp283 rp284 h1 h2
  have hx22r : (17708582215284389917/409600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354255102452139324291/8192000000000000000) := imul_nn (17708582215284389917/409600000000000000) (354255102452139324291/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2901791/524288) (2907361/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (5673/1024) (2785/524288) (by norm_num) hx22
  have hc22r : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7399375511/10000000000) := cos_encl2 _ (5673/1024) (isub (7327389251/10000000000) (7399375511/10000000000) (imul_nn (7363330437/10000000000) (294537373/400000000) pt196.1 hd22.1 (by norm_num)) (imul_nx (-17970593/5000000000) (17970593/5000000000) pt196.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6726869959/10000000000) := sin_encl2 _ (5673/1024) (iadd (-3402597023/5000000000) (-6726869959/10000000000) (imul_py (-6766079733/10000000000) (-422874017/625000000) pt196.2 hd22.1 (by norm_num)) (imul_px (-39114313/10000000000) (39114313/10000000000) pt196.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7327389251/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7399375511/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3402597023/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6726869959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (257552691/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1316214067/10000000000) := imul_nn (257552691/2000000000) (1316214067/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-302630003/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-236444851/2000000000) := imul_px (-302630003/2500000000) (-236444851/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-89764197/1250000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-14049009/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1939660171/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1337081729/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1455585/8388608) := rpow_mid 23 (by norm_num) rp285 rp286 h1 h2
  have hx23r : (8981623181526346087/204800000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359349585605094896529/8192000000000000000) := imul_nn (8981623181526346087/204800000000000000) (359349585605094896529/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1613871/262144) (1616593/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12619/2048) (1361/262144) (by norm_num) hx23
  have hc23r : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4966248751/5000000000) := cos_encl2 _ (12619/2048) (isub (9919772037/10000000000) (4966248751/5000000000) (imul_nn (9926067879/10000000000) (496310083/500000000) pt199.1 hd23.1 (by norm_num)) (imul_nx (-3147921/5000000000) (3147921/5000000000) pt199.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-58054951/500000000) := sin_encl2 _ (12619/2048) (iadd (-1264185133/10000000000) (-58054951/500000000) (imul_py (-1212650249/10000000000) (-75789619/625000000) pt199.2 hd23.1 (by norm_num)) (imul_px (-12883721/2500000000) (12883721/2500000000) pt199.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9919772037/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4966248751/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-1264185133/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-58054951/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1700315253/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (344695911/2000000000) := imul_nn (1700315253/10000000000) (344695911/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-219360461/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-39804027/2000000000) := imul_px (-219360461/10000000000) (-39804027/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (982201677/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1611087483/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-269877579/1250000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-192012733/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1421389/8388608) := rpow_mid 24 (by norm_num) rp287 rp288 h1 h2
  have hx24r : (18207070394057968729/409600000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364227215334789849701/8192000000000000000) := imul_nn (18207070394057968729/409600000000000000) (364227215334789849701/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (61371/131072) (62789/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (485/1024) (709/131072) (by norm_num) hx24
  have hc24r : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4461922163/5000000000) := cos_encl2 _ (485/1024) (isub (4437184317/5000000000) (4461922163/5000000000) (imul_nn (4449520691/5000000000) (4449585789/5000000000) pt202.1 hd24.1 (by norm_num)) (imul_px (-6168187/2500000000) (6168187/2500000000) pt202.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (921871933/2000000000) := sin_encl2 _ (485/1024) (iadd (4513017409/10000000000) (921871933/2000000000) (imul_nn (4561155171/10000000000) (4561221903/10000000000) pt202.2 hd24.1 (by norm_num)) (imul_px (-24068881/5000000000) (24068881/5000000000) pt202.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4437184317/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4461922163/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4513017409/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (921871933/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (742571497/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (47252529/312500000) := imul_nn (742571497/5000000000) (47252529/312500000) hp24 hc24 (by norm_num)
  have hi24 : (377631157/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (781022683/10000000000) := imul_nn (377631157/5000000000) (781022683/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (2467344671/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3123168411/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-701879159/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-755079181/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (43417/262144) := rpow_mid 25 (by norm_num) rp289 rp290 h1 h2
  have hx25r : (2305117450083063703/51200000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (368905701660772829093/8192000000000000000) := imul_nn (2305117450083063703/51200000000000000) (368905701660772829093/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1090019/1048576) (1101341/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (535/512) (5661/1048576) (by norm_num) hx25
  have hc25r : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5066387971/10000000000) := cos_encl2 _ (535/512) (isub (310808051/625000000) (5066387971/10000000000) (imul_nn (627452727/1250000000) (5019694971/10000000000) pt205.1 hd25.1 (by norm_num)) (imul_px (-46693/10000000) (46693/10000000) pt205.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8675953323/10000000000) := sin_encl2 _ (535/512) (iadd (107770339/125000000) (8675953323/10000000000) (imul_nn (10810909/12500000) (8648853243/10000000000) pt205.2 hd25.1 (by norm_num)) (imul_px (-338751/125000000) (338751/125000000) pt205.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (310808051/625000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (5066387971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (107770339/125000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8675953323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (813337127/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (52444307/625000000) := imul_nn (813337127/10000000000) (52444307/625000000) hp25 hc25 (by norm_num)
  have hi25 : (705046231/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (5613027/39062500) := imul_nn (705046231/5000000000) (5613027/39062500) hp25 hs25 (by norm_num)
  have hS25 : (1640340899/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3962277323/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (98971/156250000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (681855731/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2718473/16777216) := rpow_mid 26 (by norm_num) rp291 rp292 h1 h2
  have hx26r : (18665635066319656473/409600000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373400669933131019267/8192000000000000000) := imul_nn (18665635066319656473/409600000000000000) (373400669933131019267/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1664797/1048576) (1676515/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3263/2048) (5859/1048576) (by norm_num) hx26
  have hc26r : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-168769837/10000000000) := cos_encl2 _ (3263/2048) (isub (-280496703/10000000000) (-168769837/10000000000) (imul_py (-14039689/625000000) (-56157879/2500000000) pt208.1 hd26.1 (by norm_num)) (imul_px (-55861679/10000000000) (55861679/10000000000) pt208.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998731803/10000000000) := sin_encl2 _ (3263/2048) (iadd (2499016351/2500000000) (9998731803/10000000000) (imul_nn (999732057/1000000000) (9997476637/10000000000) pt208.2 hd26.1 (by norm_num)) (imul_nx (-627583/5000000000) (627583/5000000000) pt208.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-280496703/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-168769837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (2499016351/2500000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (9998731803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-5681237/1250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-13500251/5000000000) := imul_px (-5681237/1250000000) (-13500251/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (19990153/125000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (324026137/2000000000) := imul_nn (19990153/125000000) (324026137/2000000000) hp26 hs26 (by norm_num)
  have hS26 : (1617615951/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3935276821/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (100346649/625000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (143874151/625000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-347411157/2000000000) (-1415413957/10000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (2807060313/1250000000) (8051262121/2500000000) hT hI26 (by norm_num)
  have e3 := icmul (-73856081/625000000) (-175503263/2500000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (19537729423/10000000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (1203504859/400000000) := iadd (19537729423/10000000000) (1203504859/400000000) (iadd (20719426719/10000000000) (30789634527/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11312648661/2500000000) (13763741169/2500000000) hT hS26 (by norm_num)
  have f2 := imul_py (-127013899/1250000000) (-702426543/10000000000) hM hI26 (by norm_num)
  have f3 := icmul (259871989/62500000) (4212339781/1000000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (3829623377/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (3622889407/2500000000) := isub (3829623377/10000000000) (3622889407/2500000000) (isub (45953021187/10000000000) (14017768967/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (11812719/10000000000) (20061869/10000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (4473577599/2000000000) (2833226279/1250000000) hT hi26 (by norm_num)
  have hY := iadd (11189850357/5000000000) (22685872101/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12716983/200000000) (-47206383/1250000000) hT hr26 (by norm_num)
  have v2 := imul_py (-715135811/10000000000) (-139931071/2000000000) hM hi26 (by norm_num)
  have hYI := isub (12761241/2000000000) (337484747/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-391943066627/2000000000) (-1958754179477/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4097700119/2500000000) (17487640381/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (2644367307/5000000000) (8906885809/10000000000) hw hr26 (by norm_num)
  have g2 := imul_nn (1310618437/5000000000) (2833226279/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (247186609/312500000) (1467514011/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9935143/1250000000) (-2765999/625000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-79374873627/2500000000) (-313246365897/10000000000) hw hi26 (by norm_num)
  have hZI := isub (313166884753/10000000000) (79363809631/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2055036461/2500000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (18935399683/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2332310509/5000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (3095427853/2000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2055036461/2500000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2332310509/5000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (143/256) (9/16) (114607/8192) (2718473/16777216) (2055036461/2500000000) (2332310509/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (114607/8192) ≤ t) (h4 : t ≤ (57317/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114607/8192) ≤ t ∧ t ≤ (57317/4096) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp243 rp244 h1 h2
  have hx2r : (39719759461163458749/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19864558474102661189/2048000000000000000) := imul_nn (39719759461163458749/4096000000000000000) (19864558474102661189/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1789799/524288) (1791129/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3497/1024) (665/524288) (by norm_num) hx2
  have hc2r : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1925005209/2000000000) := cos_encl2 _ (3497/1024) (isub (-4815942193/5000000000) (-1925005209/2000000000) (imul_py (-9628459089/10000000000) (-4814225671/5000000000) pt214.1 hd2.1 (by norm_num)) (imul_nx (-3425297/10000000000) (3425297/10000000000) pt214.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344149581/5000000000) := sin_encl2 _ (3497/1024) (iadd (-1356363279/5000000000) (-1344149581/5000000000) (imul_py (-2700513947/10000000000) (-2700511773/10000000000) pt214.2 hd2.1 (by norm_num)) (imul_nx (-12212611/10000000000) (12212611/10000000000) pt214.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4815942193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1925005209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1356363279/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1344149581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1634925159/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6517370783/10000000000) := imul_px (-1634925159/2500000000) (-6517370783/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-46046077/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-910160779/5000000000) := imul_px (-46046077/250000000) (-910160779/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (865074841/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3482629217/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-46046077/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-910160779/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp245 rp246 h1 h2
  have hx3r : (62954329283639634523/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62969160549641015683/4096000000000000000) := imul_nn (62954329283639634523/4096000000000000000) (62969160549641015683/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (367439/131072) (367921/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5745/2048) (241/131072) (by norm_num) hx3
  have hc3r : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9433349797/10000000000) := cos_encl2 _ (5745/2048) (isub (-9445505003/10000000000) (-9433349797/10000000000) (imul_py (-9439435379/10000000000) (-9439419421/10000000000) pt215.1 hd3.1 (by norm_num)) (imul_px (-758703/1250000000) (758703/1250000000) pt215.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3318425623/10000000000) := sin_encl2 _ (5745/2048) (iadd (3283707761/10000000000) (3318425623/10000000000) (imul_nn (3301063901/10000000000) (3301069483/10000000000) pt215.2 hd3.1 (by norm_num)) (imul_nx (-867807/500000000) (867807/500000000) pt215.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9445505003/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9433349797/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3283707761/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3318425623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1022676663/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2542465891/5000000000) := imul_px (-1022676663/2000000000) (-2542465891/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1770042489/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1796450503/10000000000) := imul_nn (1770042489/10000000000) (1796450503/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1653083951/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-320460513/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-71800591/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-4774211/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp247 rp248 h1 h2
  have hx4r : (79439518922380209753/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3972911694817987363/204800000000000000) := imul_nn (79439518922380209753/4096000000000000000) (3972911694817987363/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (285661/524288) (288291/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (1121/2048) (1315/524288) (by norm_num) hx4
  have hc4r : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8552050787/10000000000) := cos_encl2 _ (1121/2048) (isub (8525917077/10000000000) (8552050787/10000000000) (imul_nn (4269485251/5000000000) (4269498681/5000000000) pt216.1 hd4.1 (by norm_num)) (imul_px (-522137/400000000) (522137/400000000) pt216.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (209031707/400000000) := sin_encl2 _ (1121/2048) (iadd (5182941899/10000000000) (209031707/400000000) (imul_nn (5204359101/10000000000) (5204375473/10000000000) pt216.2 hd4.1 (by norm_num)) (imul_px (-10708601/5000000000) (10708601/5000000000) pt216.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8525917077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (8552050787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5182941899/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (209031707/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3909148969/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (788485057/2000000000) := imul_nn (3909148969/10000000000) (788485057/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (118819429/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2409047571/10000000000) := imul_nn (118819429/500000000) (2409047571/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1128032509/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (14625767/62500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2304587989/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (596294129/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp249 rp250 h1 h2
  have hx5r : (184452850830227970369/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9224815282703632183/409600000000000000) := imul_nn (184452850830227970369/8192000000000000000) (9224815282703632183/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1922385/524288) (1925295/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7515/2048) (1455/524288) (by norm_num) hx5
  have hc5r : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8624954293/10000000000) := cos_encl2 _ (7515/2048) (isub (-4326471573/5000000000) (-8624954293/10000000000) (imul_py (-4319482677/5000000000) (-1727786417/2000000000) pt217.1 hd5.1 (by norm_num)) (imul_nx (-218403/156250000) (218403/156250000) pt217.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-626587367/1250000000) := sin_encl2 _ (7515/2048) (iadd (-5060667913/10000000000) (-626587367/1250000000) (imul_py (-5036693123/10000000000) (-2518336863/5000000000) pt217.2 hd5.1 (by norm_num)) (imul_nx (-2397479/1000000000) (2397479/1000000000) pt217.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4326471573/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8624954293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5060667913/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-626587367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3521467851/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3488076411/10000000000) := imul_px (-3521467851/10000000000) (-3488076411/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2059528077/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-101360983/500000000) := imul_px (-2059528077/10000000000) (-101360983/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1265402833/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1147953691/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (30632489/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (44744607/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp251 rp252 h1 h2
  have hx6r : (205348177489712656447/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20539655499559088113/819200000000000000) := imul_nn (205348177489712656447/8192000000000000000) (20539655499559088113/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1629791/262144) (1631393/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12739/2048) (801/262144) (by norm_num) hx6
  have hc6r : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (623881437/625000000) := cos_encl2 _ (12739/2048) (isub (4989105363/5000000000) (623881437/625000000) (imul_nn (9980133563/10000000000) (1996036031/2000000000) pt218.1 hd6.1 (by norm_num)) (imul_nx (-1922837/10000000000) (1922837/10000000000) pt218.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299395227/5000000000) := sin_encl2 _ (12739/2048) (iadd (-659783723/10000000000) (-299395227/5000000000) (imul_py (-314644279/5000000000) (-629285619/10000000000) pt218.2 hd6.1 (by norm_num)) (imul_px (-6099033/2000000000) (6099033/2000000000) pt218.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4989105363/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (623881437/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-659783723/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-299395227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3642020841/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3669034561/10000000000) := imul_nn (3642020841/10000000000) (3669034561/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-242510951/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-218556951/10000000000) := imul_px (-242510951/10000000000) (-218556951/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (297077251/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (252108087/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2548961/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (27879981/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp253 rp254 h1 h2
  have hx7r : (223014924452675214053/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27883433003363611167/1024000000000000000) := imul_nn (223014924452675214053/8192000000000000000) (27883433003363611167/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (547965/262144) (549763/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (67/32) (899/262144) (by norm_num) hx7
  have hc7r : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4964672197/10000000000) := cos_encl2 _ (67/32) (isub (-1256030713/2500000000) (-4964672197/10000000000) (imul_py (-499441221/1000000000) (-4994382839/10000000000) pt219.1 hd7.1 (by norm_num)) (imul_px (-14855321/5000000000) (14855321/5000000000) pt219.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (173612113/200000000) := sin_encl2 _ (67/32) (iadd (8646298899/10000000000) (173612113/200000000) (imul_nn (8663426801/10000000000) (2165869437/2500000000) pt219.2 hd7.1 (by norm_num)) (imul_nx (-8563951/5000000000) (8563951/5000000000) pt219.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1256030713/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-4964672197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8646298899/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (173612113/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-423578533/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1661585767/10000000000) := imul_px (-423578533/2500000000) (-1661585767/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2893759471/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (365926383/1250000000) := imul_nn (2893759471/10000000000) (365926383/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (170575969/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (859495103/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (181019277/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3066810969/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp255 rp256 h1 h2
  have hx8r : (238318556767193806907/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (119187350844514229459/4096000000000000000) := imul_nn (238318556767193806907/8192000000000000000) (119187350844514229459/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4151183/1048576) (4158577/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8115/2048) (3697/1048576) (by norm_num) hx8
  have hc8r : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6790449731/10000000000) := cos_encl2 _ (8115/2048) (isub (-3421043773/5000000000) (-6790449731/10000000000) (imul_py (-3408144911/5000000000) (-1363249491/2000000000) pt220.1 hd8.1 (by norm_num)) (imul_nx (-6449431/2500000000) (6449431/2500000000) pt220.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3646450937/5000000000) := sin_encl2 _ (8115/2048) (iadd (-7341012203/10000000000) (-3646450937/5000000000) (imul_py (-3658489889/5000000000) (-7316934299/10000000000) pt220.2 hd8.1 (by norm_num)) (imul_nx (-961297/400000000) (961297/400000000) pt220.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-3421043773/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6790449731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7341012203/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3646450937/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-535387783/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-16865539/80000000) := imul_px (-535387783/2500000000) (-16865539/80000000) hp8 hc8 (by norm_num)
  have hi8 : (-1148856463/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2264185839/10000000000) := imul_px (-1148856463/5000000000) (-2264185839/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-182405907/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-156087159/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (299297753/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (80262513/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp257 rp258 h1 h2
  have hx9r : (62954329283666223347/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125938321099231191187/4096000000000000000) := imul_nn (62954329283666223347/2048000000000000000) (125938321099231191187/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (367439/65536) (367921/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (5745/1024) (241/65536) (by norm_num) hx9
  have hc9r : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1568701117/2000000000) := cos_encl2 _ (5745/1024) (isub (1949404411/2500000000) (1568701117/2000000000) (imul_nn (3910267587/5000000000) (1564117611/2000000000) pt221.1 hd9.1 (by norm_num)) (imul_nx (-2291753/1000000000) (2291753/1000000000) pt221.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6203245091/10000000000) := sin_encl2 _ (5745/1024) (iadd (-1252161119/2000000000) (-6203245091/10000000000) (imul_py (-6232046413/10000000000) (-6232004273/10000000000) pt221.2 hd9.1 (by norm_num)) (imul_px (-14379591/5000000000) (14379591/5000000000) pt221.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1949404411/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1568701117/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1252161119/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6203245091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2265688851/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1149334839/5000000000) := imul_nn (2265688851/10000000000) (1149334839/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-91741657/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-180242529/1000000000) := imul_px (-91741657/500000000) (-180242529/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (161288319/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (524986203/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-618118817/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-6248751/62500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp259 rp260 h1 h2
  have hx10r : (26389236975266135777/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65988634887595430673/2048000000000000000) := imul_nn (26389236975266135777/819200000000000000) (65988634887595430673/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (418091/524288) (422101/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1641/2048) (2005/524288) (by norm_num) hx10
  have hc10r : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6985421601/10000000000) := cos_encl2 _ (1641/2048) (isub (3465218181/5000000000) (6985421601/10000000000) (imul_nn (6957903541/10000000000) (3478977211/5000000000) pt222.1 hd10.1 (by norm_num)) (imul_px (-27467179/10000000000) (27467179/10000000000) pt222.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3604504441/5000000000) := sin_encl2 _ (1641/2048) (iadd (1788934667/2500000000) (3604504441/5000000000) (imul_nn (3591173757/5000000000) (1795600009/2500000000) pt222.2 hd10.1 (by norm_num)) (imul_px (-13304423/5000000000) (13304423/5000000000) pt222.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (3465218181/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (6985421601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1788934667/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3604504441/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (474460789/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1930185747/10000000000) := imul_nn (474460789/2500000000) (1930185747/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (391908069/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (995983277/5000000000) := imul_nn (391908069/2000000000) (995983277/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2704284751/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2980158153/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (723302711/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (496083197/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp261 rp262 h1 h2
  have hx11r : (137407791764747759219/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (137440163351035357371/4096000000000000000) := imul_nn (137407791764747759219/4096000000000000000) (137440163351035357371/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2234225/1048576) (2242703/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1093/512) (4239/1048576) (by norm_num) hx11
  have hc11r : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2655620301/5000000000) := cos_encl2 _ (1093/512) (isub (-5379615973/10000000000) (-2655620301/5000000000) (imul_py (-334090633/625000000) (-5345406447/10000000000) pt223.1 hd11.1 (by norm_num)) (imul_px (-6833169/2000000000) (6833169/2000000000) pt223.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8473009711/10000000000) := sin_encl2 _ (1093/512) (iadd (32928599/39062500) (8473009711/10000000000) (imul_nn (8451330997/10000000000) (4225700029/5000000000) pt223.2 hd11.1 (by norm_num)) (imul_nx (-21609653/10000000000) (21609653/10000000000) pt223.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5379615973/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2655620301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (32928599/39062500) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8473009711/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-88087873/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-275703561/2000000000) := imul_px (-88087873/625000000) (-275703561/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1093955427/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2219844411/10000000000) := imul_nn (1093955427/5000000000) (2219844411/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1294878783/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (400410087/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (582242713/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (642402161/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp263 rp264 h1 h2
  have hx12r : (284787696412145929241/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (142427394445949980081/4096000000000000000) := imul_nn (284787696412145929241/8192000000000000000) (142427394445949980081/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1755163/524288) (1759717/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6865/2048) (2277/524288) (by norm_num) hx12
  have hc12r : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4885093969/5000000000) := cos_encl2 _ (6865/2048) (isub (-195768521/200000000) (-4885093969/5000000000) (imul_py (-9779353109/10000000000) (-9779260879/10000000000) pt224.1 hd12.1 (by norm_num)) (imul_nx (-9072941/10000000000) (9072941/10000000000) pt224.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023293827/5000000000) := sin_encl2 _ (6865/2048) (iadd (-1065775731/5000000000) (-1023293827/5000000000) (imul_py (-208907941/1000000000) (-1044529853/5000000000) pt224.2 hd12.1 (by norm_num)) (imul_nx (-10618013/2500000000) (10618013/2500000000) pt224.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-195768521/200000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4885093969/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-1065775731/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1023293827/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-305350897/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-30183753/125000000) := imul_px (-305350897/1250000000) (-30183753/125000000) hp12 hc12 (by norm_num)
  have hi12 : (-33246977/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-25290689/500000000) := imul_px (-33246977/625000000) (-25290689/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-1147928393/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-203264973/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2379261933/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (108247881/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp265 rp266 h1 h2
  have hx13r : (293961151010486869593/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14701520232167410031/409600000000000000) := imul_nn (293961151010486869593/8192000000000000000) (14701520232167410031/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4684903/1048576) (4693913/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (9159/2048) (4505/1048576) (by norm_num) hx13
  have hc13r : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-467484331/2000000000) := cos_encl2 _ (9159/2048) (isub (-121045117/500000000) (-467484331/2000000000) (imul_py (-2379172977/10000000000) (-1189575509/5000000000) pt225.1 hd13.1 (by norm_num)) (imul_nx (-41729363/10000000000) (41729363/10000000000) pt225.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9702542871/10000000000) := sin_encl2 _ (9159/2048) (iadd (-9723075809/10000000000) (-9702542871/10000000000) (imul_py (-9712854161/10000000000) (-9712764519/10000000000) pt225.2 hd13.1 (by norm_num)) (imul_nx (-638853/625000000) (638853/625000000) pt225.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-121045117/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-467484331/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9723075809/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9702542871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-288872181/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-552260131/10000000000) := imul_px (-288872181/5000000000) (-552260131/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-145024753/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-286551187/1250000000) := imul_px (-145024753/625000000) (-286551187/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-345134551/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1365320023/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (11773177/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (413787529/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp267 rp268 h1 h2
  have hx14r : (3780680542188854653/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18907856120201123023/512000000000000000) := imul_nn (3780680542188854653/102400000000000000) (18907856120201123023/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2886089/524288) (2890807/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (11283/2048) (2359/524288) (by norm_num) hx14
  have hc14r : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3591647693/5000000000) := cos_encl2 _ (11283/2048) (isub (222510209/312500000) (3591647693/5000000000) (imul_nn (7151774839/10000000000) (1430369447/2000000000) pt226.1 hd14.1 (by norm_num)) (imul_nx (-31448151/10000000000) (31448151/10000000000) pt226.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3478552409/5000000000) := sin_encl2 _ (11283/2048) (iadd (-7021534119/10000000000) (-3478552409/5000000000) (imul_py (-1747338711/2500000000) (-6989284093/10000000000) pt226.2 hd14.1 (by norm_num)) (imul_px (-1287171/400000000) (1287171/400000000) pt226.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (222510209/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3591647693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-7021534119/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3478552409/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1613625117/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (411191483/2500000000) := imul_nn (1613625117/10000000000) (411191483/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-803863651/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-788317697/5000000000) := imul_px (-803863651/5000000000) (-788317697/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-56023819/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (279445909/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1548861417/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-232569573/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp269 rp270 h1 h2
  have hx15r : (310361509397613365497/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (606317630377447703/16000000000000000) := imul_nn (310361509397613365497/8192000000000000000) (606317630377447703/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (48971/262144) (51381/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (49/256) (1205/262144) (by norm_num) hx15
  have hc15r : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9826121581/10000000000) := cos_encl2 _ (49/256) (isub (1226066041/1250000000) (9826121581/10000000000) (imul_nn (4908636547/5000000000) (1963475363/2000000000) pt227.1 hd15.1 (by norm_num)) (imul_px (-4372383/5000000000) (4372383/5000000000) pt227.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (38950483/200000000) := sin_encl2 _ (49/256) (iadd (232156097/1250000000) (38950483/200000000) (imul_nn (1902376413/10000000000) (1902396513/10000000000) pt227.2 hd15.1 (by norm_num)) (imul_px (-45127637/10000000000) (45127637/10000000000) pt227.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1226066041/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9826121581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (232156097/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (38950483/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (267277421/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (216483709/1000000000) := imul_nn (267277421/1250000000) (216483709/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (80974539/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (85813563/2000000000) := imul_nn (80974539/2000000000) (85813563/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (202617173/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2444282999/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-571994361/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-14675601/200000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp271 rp272 h1 h2
  have hx16r : (158879037844813482547/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39729116948167206573/1024000000000000000) := imul_nn (158879037844813482547/4096000000000000000) (39729116948167206573/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1142543/1048576) (1152241/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2241/2048) (4849/1048576) (by norm_num) hx16
  have hc16r : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2314162829/5000000000) := cos_encl2 _ (2241/2048) (isub (2273047147/5000000000) (2314162829/5000000000) (imul_nn (4587185451/10000000000) (4587234501/10000000000) pt228.1 hd16.1 (by norm_num)) (imul_px (-41091157/10000000000) (41091157/10000000000) pt228.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8907003939/10000000000) := sin_encl2 _ (2241/2048) (iadd (8864482817/10000000000) (8907003939/10000000000) (imul_nn (69419499/78125000) (2221447721/2500000000) pt228.2 hd16.1 (by norm_num)) (imul_px (-4242611/2000000000) (4242611/2000000000) pt228.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (2273047147/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2314162829/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8864482817/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8907003939/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (955698003/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (983581439/10000000000) := imul_nn (955698003/10000000000) (983581439/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (931763397/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (473214527/2500000000) := imul_nn (931763397/5000000000) (473214527/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2981869733/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1713932219/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (89942259/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (579539029/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp273 rp274 h1 h2
  have hx17r : (81176520430535754133/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (162391289241321431187/4096000000000000000) := imul_nn (81176520430535754133/2048000000000000000) (162391289241321431187/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2031677/1048576) (2041795/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1989/1024) (5059/1048576) (by norm_num) hx17
  have hc17r : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-717189011/2000000000) := cos_encl2 _ (1989/1024) (isub (-3675894691/10000000000) (-717189011/2000000000) (imul_py (-3630941003/10000000000) (-3630898743/10000000000) pt229.1 hd17.1 (by norm_num)) (imul_px (-5619211/1250000000) (5619211/1250000000) pt229.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9335042727/10000000000) := sin_encl2 _ (1989/1024) (iadd (9299898327/10000000000) (9335042727/10000000000) (imul_nn (1863483261/2000000000) (9317524749/10000000000) pt229.2 hd17.1 (by norm_num)) (imul_nx (-8758989/5000000000) (8758989/5000000000) pt229.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-3675894691/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-717189011/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9299898327/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9335042727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-755165671/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-364288811/5000000000) := imul_px (-755165671/10000000000) (-364288811/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (944757617/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1917765441/10000000000) := imul_nn (944757617/5000000000) (1917765441/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1113352031/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (84352713/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1304526653/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3076843499/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp275 rp276 h1 h2
  have hx18r : (41407104507137242121/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8283371902369289401/204800000000000000) := imul_nn (41407104507137242121/1024000000000000000) (8283371902369289401/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2870295/1048576) (2880489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (351/128) (5097/1048576) (by norm_num) hx18
  have hc18r : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9193913393/10000000000) := cos_encl2 _ (351/128) (isub (-9231827267/10000000000) (-9193913393/10000000000) (imul_py (-575807797/625000000) (-2303203977/2500000000) pt230.1 hd18.1 (by norm_num)) (imul_px (-3780503/2000000000) (3780503/2000000000) pt230.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3933486741/10000000000) := sin_encl2 _ (351/128) (iadd (384387499/1000000000) (3933486741/10000000000) (imul_nn (1944328947/5000000000) (3888703837/10000000000) pt230.2 hd18.1 (by norm_num)) (imul_nx (-5597863/1250000000) (5597863/1250000000) pt230.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-9231827267/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9193913393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (384387499/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3933486741/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-367392831/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-452219553/2500000000) := imul_px (-367392831/2000000000) (-452219553/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (378136133/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (391345827/5000000000) := imul_nn (378136133/5000000000) (391345827/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (389739907/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (222602151/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (841331393/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3859535153/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp277 rp278 h1 h2
  have hx19r : (337453318085220343893/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (21095801121116774689/512000000000000000) := imul_nn (337453318085220343893/8192000000000000000) (21095801121116774689/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1831567/524288) (1836913/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7165/2048) (2673/524288) (by norm_num) hx19
  have hc19r : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93517593/100000000) := cos_encl2 _ (7165/2048) (isub (-9387509427/10000000000) (-93517593/100000000) (imul_py (-9369695251/10000000000) (-2342393369/2500000000) pt231.1 hd19.1 (by norm_num)) (imul_nx (-556693/312500000) (556693/312500000) pt231.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3446295559/10000000000) := sin_encl2 _ (7165/2048) (iadd (-885470203/2500000000) (-3446295559/10000000000) (imul_py (-873527723/2500000000) (-3494065479/10000000000) pt231.2 hd19.1 (by norm_num)) (imul_nx (-149281/31250000) (149281/31250000) pt231.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9387509427/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-93517593/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-885470203/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3446295559/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-226546287/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1784818561/10000000000) := imul_px (-226546287/1250000000) (-1784818561/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-341901099/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-131547703/2000000000) := imul_px (-341901099/5000000000) (-131547703/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1422630389/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-894409957/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1340761687/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1600898319/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp279 rp280 h1 h2
  have hx20r : (343331888675094286743/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (171706386723345458179/4096000000000000000) := imul_nn (343331888675094286743/8192000000000000000) (171706386723345458179/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1103945/262144) (1106615/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (8635/2048) (1335/262144) (by norm_num) hx20
  have hc20r : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714971771/10000000000) := cos_encl2 _ (8635/2048) (isub (-4804608111/10000000000) (-4714971771/10000000000) (imul_py (-4759820803/10000000000) (-4759759079/10000000000) pt232.1 hd20.1 (by norm_num)) (imul_nx (-11196827/2500000000) (11196827/2500000000) pt232.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770195779/10000000000) := sin_encl2 _ (8635/2048) (iadd (-8818789749/10000000000) (-8770195779/10000000000) (imul_py (-4397274893/5000000000) (-4397217871/5000000000) pt232.2 hd20.1 (by norm_num)) (imul_nx (-24239963/10000000000) (24239963/10000000000) pt232.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4804608111/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4714971771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8818789749/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8770195779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-901386659/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-437138889/5000000000) := imul_px (-901386659/10000000000) (-437138889/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1654482373/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-25409707/156250000) := imul_px (-1654482373/10000000000) (-25409707/156250000) hp20 hs20 (by norm_num)
  have hS20 : (-290502131/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-353737547/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1027041001/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (157557539/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp281 rp282 h1 h2
  have hx21r : (348923583020060379967/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1090643078519030309/25600000000000000) := imul_nn (348923583020060379967/8192000000000000000) (1090643078519030309/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5131427/1048576) (5142365/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (10033/2048) (5469/1048576) (by norm_num) hx21
  have hc21r : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (190582059/1000000000) := cos_encl2 _ (10033/2048) (isub (450823011/2500000000) (190582059/1000000000) (imul_nn (231817963/1250000000) (185456893/1000000000) pt233.1 hd21.1 (by norm_num)) (imul_nx (-2562583/500000000) (2562583/500000000) pt233.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9816717579/10000000000) := sin_encl2 _ (10033/2048) (iadd (-4918098391/5000000000) (-9816717579/10000000000) (imul_py (-9826524009/10000000000) (-614149397/625000000) pt233.2 hd21.1 (by norm_num)) (imul_px (-9672773/10000000000) (9672773/10000000000) pt233.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (450823011/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (190582059/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4918098391/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9816717579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (16266249/500000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (21745977/625000000) := imul_nn (16266249/500000000) (21745977/625000000) hp21 hc21 (by norm_num)
  have hi21 : (-1795742663/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-354199251/2000000000) := imul_px (-1795742663/10000000000) (-354199251/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-499673017/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1420752103/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-384350831/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-39084173/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp283 rp284 h1 h2
  have hx22r : (354255102451928447411/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (177169280299190011521/4096000000000000000) := imul_nn (354255102451928447411/8192000000000000000) (177169280299190011521/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5813823/1048576) (5824961/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5683/1024) (5569/1048576) (by norm_num) hx22
  have hc22r : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7464708277/10000000000) := cos_encl2 _ (5683/1024) (isub (7393501263/10000000000) (7464708277/10000000000) (imul_nn (7429052381/10000000000) (7429157159/10000000000) pt234.1 hd22.1 (by norm_num)) (imul_nx (-17775559/5000000000) (17775559/5000000000) pt234.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1330859791/2000000000) := sin_encl2 _ (5683/1024) (iadd (-6733306053/10000000000) (-1330859791/2000000000) (imul_py (-1673462427/2500000000) (-66937553/100000000) pt234.2 hd22.1 (by norm_num)) (imul_px (-7891269/2000000000) (7891269/2000000000) pt234.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7393501263/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7464708277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6733306053/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1330859791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (649691207/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (165979447/1250000000) := imul_nn (649691207/5000000000) (165979447/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-37429139/312500000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1169470151/10000000000) := imul_px (-37429139/312500000) (-1169470151/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-349654827/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-92916527/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-196643411/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-170611377/1250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1455585/8388608) := rpow_mid 23 (by norm_num) rp285 rp286 h1 h2
  have hx23r : (179674792802441952521/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (179717121974462503899/4096000000000000000) := imul_nn (179674792802441952521/4096000000000000000) (179717121974462503899/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (808269/131072) (809651/131072) hx23r (by norm_num)
  have hd23 := dtrig _ (395/64) (691/131072) (by norm_num) hx23
  have hc23r : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4971985043/5000000000) := cos_encl2 _ (395/64) (isub (9932119837/10000000000) (4971985043/5000000000) (imul_nn (2484493977/2500000000) (1987622803/2000000000) pt235.1 hd23.1 (by norm_num)) (imul_nx (-5856071/10000000000) (5856071/10000000000) pt235.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-264599411/2500000000) := sin_encl2 _ (395/64) (iadd (-2907997/25000000) (-264599411/2500000000) (imul_py (-1110805941/10000000000) (-1110790503/10000000000) pt235.2 hd23.1 (by norm_num)) (imul_px (-52392859/10000000000) (52392859/10000000000) pt235.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9932119837/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4971985043/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-2907997/25000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-264599411/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1702431749/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1725470269/10000000000) := imul_nn (1702431749/10000000000) (1725470269/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-50459347/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-11338527/625000000) := imul_px (-50459347/2500000000) (-11338527/625000000) hp23 hs23 (by norm_num)
  have hS23 : (200624419/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (816276871/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1084135749/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-193288431/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1421389/8388608) := rpow_mid 24 (by norm_num) rp287 rp288 h1 h2
  have hx24r : (364227215334578743607/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (182156511394104634231/4096000000000000000) := imul_nn (364227215334578743607/8192000000000000000) (182156511394104634231/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (502297/1048576) (513511/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (31/64) (5607/1048576) (by norm_num) hx24
  have hc24r : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8874561331/10000000000) := cos_encl2 _ (31/64) (isub (110307941/125000000) (8874561331/10000000000) (imul_nn (1769907009/2000000000) (4424830783/5000000000) pt236.1 hd24.1 (by norm_num)) (imul_px (-4979953/2000000000) (4979953/2000000000) pt236.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1175968709/2500000000) := sin_encl2 _ (31/64) (iadd (2304582761/5000000000) (1175968709/2500000000) (imul_nn (1164121723/2500000000) (2328276733/5000000000) pt236.2 hd24.1 (by norm_num)) (imul_px (-4732137/1000000000) (4732137/1000000000) pt236.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (110307941/125000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8874561331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2304582761/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (1175968709/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (73841001/500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (37593257/250000000) := imul_nn (73841001/500000000) (37593257/250000000) hp24 hc24 (by norm_num)
  have hi24 : (771352889/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (199259399/2500000000) := imul_nn (771352889/10000000000) (199259399/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (495988423/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1568142011/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1396918609/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-187317463/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (43417/262144) := rpow_mid 25 (by norm_num) rp289 rp290 h1 h2
  have hx25r : (46113212707570201049/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (184496305654022147383/4096000000000000000) := imul_nn (46113212707570201049/1024000000000000000) (184496305654022147383/4096000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (1101143/1048576) (1112745/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (1081/1024) (5801/1048576) (by norm_num) hx25
  have hc25r : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4974642827/10000000000) := cos_encl2 _ (1081/1024) (isub (4878280849/10000000000) (4974642827/10000000000) (imul_nn (2463212071/5000000000) (2463249767/5000000000) pt237.1 hd25.1 (by norm_num)) (imul_px (-48143293/10000000000) (48143293/10000000000) pt237.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (10911913/12500000) := sin_encl2 _ (1081/1024) (iadd (2168721957/2500000000) (10911913/12500000) (imul_nn (135970977/156250000) (87022757/100000000) pt237.2 hd25.1 (by norm_num)) (imul_px (-272547/100000000) (272547/100000000) pt237.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (4878280849/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (4974642827/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (2168721957/2500000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (10911913/12500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (398928587/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (823913833/10000000000) := imul_nn (398928587/5000000000) (823913833/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1418803407/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1445808493/10000000000) := imul_nn (1418803407/10000000000) (1445808493/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3277799289/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (792039571/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (10942399/5000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (696538641/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2718473/16777216) := rpow_mid 26 (by norm_num) rp291 rp292 h1 h2
  have hx26r : (373400669932919683959/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (186744319269828811777/4096000000000000000) := imul_nn (373400669932919683959/8192000000000000000) (186744319269828811777/4096000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1676065/1048576) (1687775/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3285/2048) (5855/1048576) (by norm_num) hx26
  have hc26r : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-138101371/5000000000) := cos_encl2 _ (3285/2048) (isub (-387821613/10000000000) (-138101371/5000000000) (imul_py (-166007383/5000000000) (-332009589/10000000000) pt238.1 hd26.1 (by norm_num)) (imul_px (-55806847/10000000000) (55806847/10000000000) pt238.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998170341/5000000000) := sin_encl2 _ (3285/2048) (iadd (999247709/1000000000) (4998170341/5000000000) (imul_nn (4997165491/5000000000) (999448679/1000000000) pt238.2 hd26.1 (by norm_num)) (imul_nx (-463473/2500000000) (463473/2500000000) pt238.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-387821613/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-138101371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (999247709/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4998170341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-62840139/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-22094033/5000000000) := imul_px (-62840139/10000000000) (-22094033/5000000000) hp26 hc26 (by norm_num)
  have hi26 : (1598638167/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1619743243/10000000000) := imul_nn (1598638167/10000000000) (1619743243/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (64299183/200000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3916009789/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (324104593/2000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (579070471/2500000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1313855/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2661763/16777216) := rpow_mid 27 (by norm_num) rp293 rp294 h1 h2
  have hx27r : (47215746962756228761/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (188907481648821710593/4096000000000000000) := imul_nn (47215746962756228761/1024000000000000000) (188907481648821710593/4096000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (1115069/524288) (1120835/524288) hx27r (by norm_num)
  have hd27 := dtrig _ (4367/2048) (2883/524288) (by norm_num) hx27
  have hc27r : (-1342836457/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10556351/20000000) := cos_encl2 _ (4367/2048) (isub (-1342836457/2500000000) (-10556351/20000000) (imul_py (-5324800917/10000000000) (-5324720411/10000000000) pt239.1 hd27.1 (by norm_num)) (imul_px (-46544911/10000000000) (46544911/10000000000) pt239.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (337400673/400000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8493705747/10000000000) := sin_encl2 _ (4367/2048) (iadd (337400673/400000000) (8493705747/10000000000) (imul_nn (8464297299/10000000000) (8464425273/10000000000) pt239.2 hd27.1 (by norm_num)) (imul_nx (-14640237/5000000000) (14640237/5000000000) pt239.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-1342836457/2500000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-10556351/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (337400673/400000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (8493705747/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-852182483/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-826687487/10000000000) := imul_px (-852182483/10000000000) (-826687487/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (660561861/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1347555619/10000000000) := imul_nn (660561861/5000000000) (1347555619/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (2362776667/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (1544661151/5000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2941646687/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3663837503/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have e1 := imul_py (-1363646173/10000000000) (-1033714791/10000000000) hM hS27 (by norm_num)
  have e2 := imul_nn (41153967511/10000000000) (5126957377/1000000000) hT hI27 (by norm_num)
  have e3 := icmul (-23008927041/10000000000) (-22320562149/10000000000) (((27:ℕ)):ℝ) (by positivity) hr27 (by norm_num)
  have hPR : (16781394297/10000000000) ≤ PRe 27 σ t ∧ PRe 27 σ t ≤ (2791529683/1000000000) := iadd (16781394297/10000000000) (2791529683/1000000000) (iadd (19895160669/5000000000) (50235858979/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16527755461/5000000000) (43230148043/10000000000) hT hS27 (by norm_num)
  have f2 := imul_py (-1617240773/10000000000) (-51478817/400000000) hM hI27 (by norm_num)
  have f3 := icmul (17835170247/5000000000) (36384001713/10000000000) (((27:ℕ)):ℝ) (by positivity) hi27 (by norm_num)
  have hPI : (-1020760183/5000000000) ≤ PIm 27 σ t ∧ PIm 27 σ t ≤ (4588524161/5000000000) := isub (-1020760183/5000000000) (4588524161/5000000000) (isub (34342481347/10000000000) (2802961801/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (14467031/400000000) (15046347/400000000) hM hr27 (by norm_num)
  have u2 := imul_nn (18482669239/10000000000) (9428447927/5000000000) hT hi27 (by norm_num)
  have hY := iadd (9422172507/5000000000) (19233054529/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11924937349/10000000000) (-361420337/312500000) hT hr27 (by norm_num)
  have v2 := imul_py (-594819473/10000000000) (-144497907/2500000000) hM hi27 (by norm_num)
  have hYI := isub (-11346945721/10000000000) (-10970631311/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-39212752831/200000000) (-1959676270633/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16394662857/10000000000) (8745880127/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (3240079703/200000000) (41770526341/2500000000) hw hr27 (by norm_num)
  have g2 := imul_nn (2165937801/10000000000) (1178555991/5000000000) hwi hi27 (by norm_num)
  have hZ := iadd (164169922951/10000000000) (84719608673/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1490617169/10000000000) (-1355326263/10000000000) hwi hr27 (by norm_num)
  have g4 := imul_py (-26420682707/1000000000) (-258897480857/10000000000) hw hi27 (by norm_num)
  have hZI := isub (32175857961/1250000000) (262851500807/10000000000) g3 g4 (by norm_num)
  have hPR2 : (306862573/400000000) ≤ PRe2 27 σ t ∧ PRe2 27 σ t ≤ (19016084871/10000000000) := PRe2_encl 27 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4238260917/10000000000) ≤ PIm2 27 σ t ∧ PIm2 27 σ t ≤ (978861953/625000000) := PIm2_encl 27 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (306862573/400000000)^2 ≤ PRe2 27 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4238260917/10000000000)^2 ≤ PIm2 27 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 27 σ t (143/256) (9/16) (57317/4096) (2661763/16777216) (306862573/400000000) (4238260917/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp27.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1310554499/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3265348439/5000000000) := imul_px (-1310554499/2000000000) (-3265348439/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1862223387/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1841822093/10000000000) := imul_px (-1862223387/10000000000) (-1841822093/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (689445501/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1734651561/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1862223387/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1841822093/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-642714511/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5112640749/10000000000) := imul_px (-642714511/1250000000) (-5112640749/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (439847699/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (893707573/5000000000) := imul_nn (439847699/2500000000) (893707573/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1694488583/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1643337627/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-102832591/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-54406947/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp143 rp144 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (980043547/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (24705083/62500000) := imul_nn (980043547/2500000000) (24705083/62500000) hp4 hc4 (by norm_num)
  have hi4 : (2407280253/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (9755129/40000000) := imul_nn (2407280253/10000000000) (9755129/40000000) hp4 hs4 (by norm_num)
  have hS4 : (445137121/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2309475653/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1152223831/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2384375303/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp146 rp147 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3532738497/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-139952941/400000000) := imul_px (-3532738497/10000000000) (-139952941/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-2091694351/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-2058654939/10000000000) := imul_px (-2091694351/10000000000) (-2058654939/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-326763223/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-37167121/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (212753311/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (81430091/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3668948807/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3696049227/10000000000) := imul_nn (3668948807/10000000000) (3696049227/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-55684609/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-198422209/10000000000) := imul_px (-55684609/2500000000) (-198422209/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (472379183/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (501340271/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-79881/80000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (25459631/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-431811223/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1694277663/10000000000) := imul_px (-431811223/2500000000) (-1694277663/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1452106679/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (734530491/2500000000) := imul_nn (1452106679/5000000000) (734530491/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (634651023/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (203105923/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2894228233/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3065420119/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp155 rp156 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2143195601/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2109669883/10000000000) := imul_px (-2143195601/10000000000) (-2109669883/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1165504701/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-91890993/400000000) := imul_px (-1165504701/5000000000) (-91890993/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-754272289/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1297246191/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (563218831/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (384072647/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp158 rp159 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1149223607/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2332001077/10000000000) := imul_nn (1149223607/5000000000) (2332001077/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-458477081/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-225111021/1250000000) := imul_px (-458477081/2500000000) (-225111021/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (197475659/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (517377443/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1270689493/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-516371437/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1899017787/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1932332981/10000000000) := imul_nn (1899017787/10000000000) (1932332981/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (995963969/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2025336469/10000000000) := imul_nn (995963969/5000000000) (2025336469/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2688920423/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2967087867/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (144247689/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (198518719/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp164 rp165 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-720121837/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1408590317/10000000000) := imul_px (-720121837/5000000000) (-1408590317/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (549323337/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2229822457/10000000000) := imul_nn (549323337/2500000000) (2229822457/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1248676749/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (31169951/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2918531793/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (805604013/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp167 rp168 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-98488307/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2433814297/10000000000) := imul_px (-98488307/400000000) (-2433814297/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-557286407/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-132819077/2500000000) := imul_px (-557286407/10000000000) (-132819077/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-606765463/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-875316747/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1180622693/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (84098117/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp170 rp171 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-112897213/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-134546619/2500000000) := imul_px (-112897213/2000000000) (-134546619/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2348442731/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2320123609/10000000000) := imul_px (-2348442731/10000000000) (-2320123609/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1778016991/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1413503223/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2560531/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (74203227/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp173 rp174 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1644268549/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1676035961/10000000000) := imul_nn (1644268549/10000000000) (1676035961/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-804998761/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-78915269/500000000) := imul_px (-804998761/5000000000) (-78915269/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-66874221/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (131266369/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1597194867/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-241457849/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp176 rp177 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2157156611/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1092043849/5000000000) := imul_nn (2157156611/10000000000) (1092043849/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (85688893/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (452550709/10000000000) := imul_nn (85688893/2000000000) (452550709/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2023408169/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (611655109/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-584375201/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-94342317/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (189684641/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (976662391/10000000000) := imul_nn (189684641/2000000000) (976662391/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (189282233/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1922488451/10000000000) := imul_nn (189282233/1000000000) (1922488451/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1485915687/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3423282827/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (90508991/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (233549983/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp182 rp183 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-781574699/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-754330367/10000000000) := imul_px (-781574699/10000000000) (-754330367/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1903408303/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (96608007/500000000) := imul_nn (1903408303/10000000000) (96608007/500000000) hp17 hs17 (by norm_num)
  have hS17 : (87610267/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (133447623/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2627480231/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (619982011/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-466332757/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1836929503/10000000000) := imul_px (-466332757/2500000000) (-1836929503/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (186694707/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (773579203/10000000000) := imul_nn (186694707/2500000000) (773579203/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (324925647/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (832022957/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3374259059/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1936744629/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp188 rp189 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1826633381/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1798744683/10000000000) := imul_px (-1826633381/10000000000) (-1798744683/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-709403769/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-34156209/500000000) := imul_px (-709403769/10000000000) (-34156209/500000000) hp19 hs19 (by norm_num)
  have hS19 : (-750853867/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-483360863/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (266485529/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1595182539/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp191 rp192 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-111877053/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-867421389/10000000000) := imul_px (-111877053/1250000000) (-867421389/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-841559277/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-827223249/5000000000) := imul_px (-841559277/5000000000) (-827223249/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1198362079/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-366828623/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (30679273/312500000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (76795929/500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (347908157/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (185188747/5000000000) := imul_nn (347908157/10000000000) (185188747/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1813655147/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-178858213/1000000000) := imul_px (-1813655147/10000000000) (-178858213/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2048816001/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1463765621/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-831918411/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-5053271/200000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp197 rp198 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (33186447/250000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (135610021/1000000000) := imul_nn (33186447/250000000) (135610021/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1198478857/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1170088711/10000000000) := imul_px (-1198478857/10000000000) (-1170088711/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-721358121/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-107665411/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-507599317/2500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1422752261/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp200 rp201 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1725375257/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1748562943/10000000000) := imul_nn (1725375257/10000000000) (1748562943/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-186564563/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-33162361/2000000000) := imul_px (-186564563/10000000000) (-33162361/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (62751071/625000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (410224383/2500000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2216961831/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-794282033/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp203 rp204 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1487004563/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1514338539/10000000000) := imul_nn (1487004563/10000000000) (1514338539/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (398171563/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (205624593/2500000000) := imul_nn (398171563/5000000000) (205624593/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (2491021699/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3155236071/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-284123741/2000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-383032847/5000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2813847/16777216) := rpow_mid 25 (by norm_num) rp206 rp207 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (23062038206739564019/512000000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (69499/65536) (70213/65536) hx25r (by norm_num)
  have hd25 := dtrig _ (2183/2048) (357/65536) (by norm_num) hx25
  have hc25r : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442343571/5000000000) := cos_encl2 _ (2183/2048) (isub (1197315167/2500000000) (2442343571/5000000000) (imul_nn (4836938021/10000000000) (4837009789/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-47677353/10000000000) (47677353/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8778682261/10000000000) := sin_encl2 _ (2183/2048) (iadd (1745170853/2000000000) (8778682261/10000000000) (imul_nn (8752203333/10000000000) (8752333193/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6587267/2500000000) (6587267/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2442343571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8778682261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (793208909/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (819251673/10000000000) := imul_nn (793208909/10000000000) (819251673/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (18064963/125000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1437838/9765625) := imul_nn (18064963/125000000) (1437838/9765625) hp25 hs25 (by norm_num)
  have hS25 : (205264413/625000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (62101371/156250000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (4915667/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (353140209/5000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (679617/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (688323/4194304) := rpow_mid 26 (by norm_num) rp209 rp210 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (186744319269723119229/4096000000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687333/1048576) (1699035/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3307/2048) (5851/1048576) (by norm_num) hx26
  have hc26r : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47950469/1250000000) := cos_encl2 _ (3307/2048) (isub (-495101799/10000000000) (-47950469/1250000000) (imul_py (-109839049/2500000000) (-87869871/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55745603/10000000000) (55745603/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (999279523/1000000000) := sin_encl2 _ (3307/2048) (iadd (998773653/1000000000) (999279523/1000000000) (imul_nn (1998037623/2000000000) (1998068729/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-490317/2000000000) (490317/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47950469/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (999279523/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-81250657/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-62156589/10000000000) := imul_px (-81250657/10000000000) (-62156589/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1618346103/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1639907549/10000000000) := imul_nn (1618346103/10000000000) (1639907549/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3202979951/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (782466231/2000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (821462219/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2346187967/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1330879/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2696253/16777216) := rpow_mid 27 (by norm_num) rp212 rp213 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (23613435206089495091/512000000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241401/1048576) (2252935/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4389/2048) (5767/1048576) (by norm_num) hx27
  have hc27r : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-536910077/1000000000) := cos_encl2 _ (4389/2048) (isub (-5461654101/10000000000) (-536910077/1000000000) (imul_py (-1353854597/2500000000) (-5415336483/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-46235713/10000000000) (46235713/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1054565241/1250000000) := sin_encl2 _ (4389/2048) (iadd (4188413457/5000000000) (1054565241/1250000000) (imul_nn (262706589/312500000) (4203368997/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-14891967/5000000000) (14891967/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-536910077/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1054565241/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-438869037/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-106478087/1250000000) := imul_px (-438869037/5000000000) (-106478087/1250000000) hp27 hc27 (by norm_num)
  have hi27 : (1329009893/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (135582671/1000000000) := imul_nn (1329009893/10000000000) (135582671/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (2325241877/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3060506459/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2971934331/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3702014677/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2608231/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (330301/2097152) := rpow_mid 28 (by norm_num) rp241 rp242 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47759237667662782593/1024000000000000000) := imul_nn (95495982954828972893/2048000000000000000) (47759237667662782593/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (21677/8192) (21771/8192) hx28r (by norm_num)
  have hd28 := dtrig _ (5431/2048) (47/8192) (by norm_num) hx28
  have hc28r : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8797431983/10000000000) := cos_encl2 _ (5431/2048) (isub (-4425776547/5000000000) (-8797431983/10000000000) (imul_py (-4412282579/5000000000) (-8824419919/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-843373/312500000) (843373/312500000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (950913807/2000000000) := sin_encl2 _ (5431/2048) (iadd (2326616587/5000000000) (950913807/2000000000) (imul_nn (2351931197/5000000000) (940787963/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2531461/500000000) (2531461/500000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8797431983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (950913807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-348529439/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-341918093/2500000000) := imul_px (-348529439/2500000000) (-341918093/2500000000) hp28 hc28 (by norm_num)
  have hi28 : (72340411/1000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (374421813/5000000000) := imul_nn (72340411/1000000000) (374421813/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (931124121/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (1692834087/10000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3695338441/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4450858303/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2557603/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2591471/16777216) := rpow_mid 29 (by norm_num) rp295 rp296 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3088780057297459239/65536000000000000) := imul_nn (24125411885910063547/512000000000000000) (3088780057297459239/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1644889/524288) (1650855/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6437/2048) (2983/524288) (by norm_num) hx29
  have hc29r : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999974343/1000000000) := cos_encl2 _ (6437/2048) (isub (-312502281/312500000) (-999974343/1000000000) (imul_py (-9999989141/10000000000) (-9999827281/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-83851/10000000000) (83851/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (21079433/5000000000) := sin_encl2 _ (6437/2048) (iadd (-7163367/1000000000) (21079433/5000000000) (imul_py (-7368761/5000000000) (-7368641/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-14224037/2500000000) (14224037/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-999974343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (21079433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1544648359/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-152441107/1000000000) := imul_px (-1544648359/10000000000) (-152441107/1000000000) hp29 hc29 (by norm_num)
  have hi29 : (-11064803/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (1302403/2000000000) := imul_px (-11064803/10000000000) (1302403/2000000000) hp29 hs29 (by norm_num)
  have hS29 : (-306762119/5000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (168423017/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (1842136819/5000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2228685159/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-600007/80000000) (273210013/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (12888886237/2500000000) (62388493413/10000000000) hT hI29 (by norm_num)
  have e3 := icmul (-44794802411/10000000000) (-4420792103/1000000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (3342870831/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (4613445599/2500000000) := iadd (3342870831/5000000000) (4613445599/2500000000) (iadd (51480544073/10000000000) (31330851713/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8587317219/10000000000) (2357367133/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-12405767/62500000) (-162626141/1000000000) hM hI29 (by norm_num)
  have f3 := icmul (-320879287/10000000000) (37769687/2000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-1787476061/2500000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (233158457/500000000) := isub (-1787476061/2500000000) (233158457/500000000) (isub (-6961055809/10000000000) (4342289853/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (672884573/10000000000) (687851223/10000000000) hM hr29 (by norm_num)
  have u2 := imul_px (-77435387/5000000000) (22786687/2500000000) hT hi29 (by norm_num)
  have hY := iadd (518013799/10000000000) (778997971/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10809993011/5000000000) (-21331706371/10000000000) hT hr29 (by norm_num)
  have v2 := imul_nx (-1449941/5000000000) (76989/156250000) hM hi29 (by norm_num)
  have hYI := isub (-10812456659/5000000000) (-21328806489/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-98078237243/500000000) (-490150789171/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (7652645111/5000000000) (820119381/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (37359564449/1250000000) (302992776423/10000000000) hw hr29 (by norm_num)
  have g2 := imul_px (-18148919/10000000000) (534063/500000000) hwi hi29 (by norm_num)
  have hZ := iadd (298858366673/10000000000) (303003457683/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2533592113/10000000000) (-291644423/1250000000) hwi hr29 (by norm_num)
  have g4 := imul_nx (-255474781/2000000000) (542608187/2500000000) hw hi29 (by norm_num)
  have hZI := isub (-4704024861/10000000000) (-1055781479/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1431006217/2000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (19065475089/10000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3500981687/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (3094518389/2000000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1431006217/2000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3500981687/10000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (71/128) (143/256) (114661/8192) (2591471/16777216) (1431006217/2000000000) (3500981687/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (143/256)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-113/256) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11391117/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp137 rp138 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6548536691/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6525850233/10000000000) := imul_px (-6548536691/10000000000) (-6525850233/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1879228971/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-14853999/80000000) := imul_px (-1879228971/10000000000) (-14853999/80000000) hp2 hs2 (by norm_num)
  have hS2 : (3451463309/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3474149767/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1879228971/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-14853999/80000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4541223/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt94.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt94.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt94.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt94.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5148458387/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-31997967/62500000) := imul_px (-5148458387/10000000000) (-31997967/62500000) hp3 hc3 (by norm_num)
  have hi3 : (869865331/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1766991081/10000000000) := imul_nn (869865331/5000000000) (1766991081/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-848497539/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1645524953/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-139498309/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-44879397/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3867077/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp143 rp144 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt95.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt95.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt95.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt95.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3909271957/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3942344151/10000000000) := imul_nn (3909271957/10000000000) (3942344151/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (484840957/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2456409933/10000000000) := imul_nn (484840957/2000000000) (2456409933/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2212276879/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1148409599/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (571176619/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2366651139/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6827779/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp146 rp147 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt96.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3522685039/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3488528633/10000000000) := imul_px (-3522685039/10000000000) (-3488528633/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-2109035667/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-415119649/2000000000) := imul_px (-2109035667/10000000000) (-415119649/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-8190051/62500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-238341887/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (175670809/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (145526447/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3083325/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt97.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3584153/9765625) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (462145657/1250000000) := imul_nn (3584153/9765625) (462145657/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-50313773/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-44186373/2500000000) := imul_px (-50313773/2500000000) (-44186373/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (73742641/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2505455821/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-25584283/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (57153701/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5657873/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt98.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-872796737/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-8564717/50000000) := imul_px (-872796737/5000000000) (-8564717/50000000) hp7 hc7 (by norm_num)
  have hi7 : (90418377/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (731777949/2500000000) := imul_nn (90418377/312500000) (731777949/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (307085519/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (792512421/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2867803781/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1520709599/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5251209/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp155 rp156 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt99.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt99.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt99.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt99.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-265908883/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-261732157/1250000000) := imul_px (-265908883/1250000000) (-261732157/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1172727861/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-577947849/2500000000) := imul_px (-1172727861/5000000000) (-577947849/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-756550013/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-260268967/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (522348059/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (364813901/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4916837/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp158 rp159 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt100.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt100.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt100.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt100.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (577888257/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (293174041/1250000000) := imul_nn (577888257/2500000000) (293174041/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1817073731/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1783713107/10000000000) := imul_px (-1817073731/10000000000) (-1783713107/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (399226501/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1044047493/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-161840709/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-210817061/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4635813/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp161 rp162 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (376907537/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (958643411/5000000000) := imul_nn (376907537/2000000000) (958643411/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (501538971/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2039059879/10000000000) := imul_nn (501538971/2500000000) (2039059879/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2682990687/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (592266863/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (177857553/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (492487287/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4395459/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp164 rp165 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-364676543/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1426777527/10000000000) := imul_px (-364676543/2500000000) (-1426777527/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1092654029/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (277251197/1250000000) := imul_nn (1092654029/5000000000) (277251197/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (244856903/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (383639197/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (289673827/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (64059683/200000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2093465/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp167 rp168 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt103.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt103.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt103.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt103.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1228803267/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1214606569/5000000000) := imul_px (-1228803267/5000000000) (-1214606569/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-144348209/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-551769961/10000000000) := imul_px (-144348209/2500000000) (-551769961/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1233322019/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-17893127/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1159672717/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2651214189/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (2001925/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp170 rp171 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt104.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-108727267/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-258980091/5000000000) := imul_px (-108727267/2000000000) (-258980091/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2353077409/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1162499301/5000000000) := imul_px (-2353077409/10000000000) (-1162499301/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-888479177/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-353154133/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1349279/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (326215587/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1920745/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp173 rp174 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt105.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt105.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt105.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt105.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1657556279/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (168909699/1000000000) := imul_nn (1657556279/10000000000) (168909699/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-798013397/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-391151491/2500000000) := imul_px (-798013397/5000000000) (-391151491/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-4776083/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (138240229/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1629758769/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1238390377/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3696259/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp176 rp177 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt106.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (86122963/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (34066573/156250000) := imul_nn (86122963/400000000) (34066573/156250000) hp15 hc15 (by norm_num)
  have hi15 : (223563673/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (471991253/10000000000) := imul_nn (223563673/5000000000) (471991253/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (254209/1250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (245674113/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1182631423/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-191599781/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3565379/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt107.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt107.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt107.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt107.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (29077293/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (479568553/5000000000) := imul_nn (29077293/312500000) (479568553/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1901571777/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (965716309/5000000000) := imul_nn (1901571777/10000000000) (965716309/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (92629543/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (853969559/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (359470177/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (582516747/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (861665/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp182 rp183 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt108.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt108.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt108.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt108.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-800348703/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-24154331/312500000) := imul_px (-800348703/10000000000) (-24154331/312500000) hp17 hc17 (by norm_num)
  have hi17 : (1895762409/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1924626327/10000000000) := imul_nn (1895762409/10000000000) (1924626327/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2163796673/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (660734911/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2614702763/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3089659821/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3338353/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt109.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt109.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt109.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt109.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1872221913/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1843982099/10000000000) := imul_px (-1872221913/10000000000) (-1843982099/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (729724409/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (756221499/10000000000) := imul_nn (729724409/10000000000) (756221499/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (7289369/250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (159791509/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (836106793/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (96147033/250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (809759/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp188 rp189 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt110.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt110.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt110.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt110.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-454938369/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-223981891/1250000000) := imul_px (-454938369/2500000000) (-223981891/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-363513201/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-700836811/10000000000) := imul_px (-363513201/5000000000) (-700836811/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-382044679/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-992897583/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (261740077/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3145044509/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (786887/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1592301/8388608) := rpow_mid 20 (by norm_num) rp191 rp192 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt111.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt111.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt111.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt111.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-878445069/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-53207201/625000000) := imul_px (-878445069/10000000000) (-53207201/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-1691515167/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1663099627/10000000000) := imul_px (-1691515167/10000000000) (-1663099627/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-481324757/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1844212799/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (925885603/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (740972441/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3062923/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (774893/4194304) := rpow_mid 21 (by norm_num) rp194 rp195 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt112.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt112.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt112.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt112.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (365009297/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (97105849/2500000000) := imul_nn (365009297/10000000000) (97105849/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-905105893/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-223105053/1250000000) := imul_px (-905105893/5000000000) (-223105053/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-255201811/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1455789403/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-884326183/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-151447771/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (746089/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1510307/8388608) := rpow_mid 22 (by norm_num) rp197 rp198 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt113.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt113.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt113.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt113.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (334901577/2500000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (684047569/5000000000) := imul_nn (334901577/2500000000) (684047569/5000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1184549277/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1156378163/10000000000) := imul_px (-1184549277/10000000000) (-1156378163/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-35100409/500000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-17538853/2000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-103443773/500000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-291854741/2000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2911165/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1473523/8388608) := rpow_mid 23 (by norm_num) rp200 rp201 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt114.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt114.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt114.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt114.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (69089879/400000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (218784149/1250000000) := imul_nn (69089879/400000000) (218784149/1250000000) hp23 hc23 (by norm_num)
  have hi23 : (-167879569/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-147160773/10000000000) := imul_px (-167879569/10000000000) (-147160773/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (205047759/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1662578927/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2236755029/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-803217239/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2842773/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2878289/16777216) := rpow_mid 24 (by norm_num) rp203 rp204 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (364398830241417481661/8192000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (524263/1048576) (535577/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1035/2048) (5657/1048576) (by norm_num) hx24
  have hc24r : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8776067383/10000000000) := cos_encl2 _ (1035/2048) (isub (4361851403/5000000000) (8776067383/10000000000) (imul_nn (4374910713/5000000000) (8749948763/10000000000) pt115.1 hd24.1 (by norm_num)) (imul_px (-1305931/500000000) (1305931/500000000) pt115.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4888527199/10000000000) := sin_encl2 _ (1035/2048) (iadd (4794045921/10000000000) (4888527199/10000000000) (imul_nn (1210312833/2500000000) (1210330447/2500000000) pt115.2 hd24.1 (by norm_num)) (imul_px (-47205411/10000000000) (47205411/10000000000) pt115.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8776067383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4888527199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1478165793/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1505616797/10000000000) := imul_nn (1478165793/10000000000) (1505616797/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (162463001/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (838672761/10000000000) := imul_nn (162463001/2000000000) (838672761/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (625851147/2500000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (792048931/2500000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-178055003/1250000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-767761717/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2778683/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2813847/16777216) := rpow_mid 25 (by norm_num) rp206 rp207 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (46134940119388055027/1024000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (280847/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2205/2048) (1393/262144) (by norm_num) hx25
  have hc25r : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197373881/2500000000) := cos_encl2 _ (2205/2048) (isub (234793207/500000000) (1197373881/2500000000) (imul_nn (4742646351/10000000000) (4742713313/10000000000) pt116.1 hd25.1 (by norm_num)) (imul_px (-46782211/10000000000) (46782211/10000000000) pt116.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828989457/10000000000) := sin_encl2 _ (2205/2048) (iadd (4389230401/5000000000) (8828989457/10000000000) (imul_nn (440183149/500000000) (8803787279/10000000000) pt116.2 hd25.1 (by norm_num)) (imul_px (-12601089/5000000000) (12601089/5000000000) pt116.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197373881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8828989457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (15554807/200000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (803286291/10000000000) := imul_nn (15554807/200000000) (803286291/10000000000) hp25 hc25 (by norm_num)
  have hi25 : (1453909861/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (23137243/156250000) := imul_nn (1453909861/10000000000) (23137243/156250000) hp25 hs25 (by norm_num)
  have hS25 : (1640572469/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (794296403/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (29469837/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (142604367/2000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (679617/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (688323/4194304) := rpow_mid 26 (by norm_num) rp209 rp210 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (373576607145972792957/8192000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1698601/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3329/2048) (5847/1048576) (by norm_num) hx26
  have hc26r : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-98192093/2000000000) := cos_encl2 _ (3329/2048) (isub (-602324889/10000000000) (-98192093/2000000000) (imul_py (-546646927/10000000000) (-546638427/10000000000) pt117.1 hd26.1 (by norm_num)) (imul_px (-27838981/5000000000) (27838981/5000000000) pt117.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (624255991/625000000) := sin_encl2 _ (3329/2048) (iadd (9981844267/10000000000) (624255991/625000000) (imul_nn (2496223111/2500000000) (9985047679/10000000000) pt117.2 hd26.1 (by norm_num)) (imul_nx (-3048177/10000000000) (3048177/10000000000) pt117.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-98192093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (624255991/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-98846931/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-79551953/10000000000) := imul_px (-98846931/10000000000) (-79551953/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (1617391361/10000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (81956817/500000000) := imul_nn (1617391361/10000000000) (81956817/500000000) hp26 hs26 (by norm_num)
  have hS26 : (3182298007/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1945965031/5000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (823430599/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (94086327/400000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1330879/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2696253/16777216) := rpow_mid 27 (by norm_num) rp212 rp213 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (47237993861601751603/1024000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252539/1048576) (2264325/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4411/2048) (5893/1048576) (by norm_num) hx27
  have hc27r : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2729203887/5000000000) := cos_encl2 _ (4411/2048) (isub (-694040899/1250000000) (-2729203887/5000000000) (imul_py (-1101082191/2000000000) (-5505324011/10000000000) pt118.1 hd27.1 (by norm_num)) (imul_px (-46916237/10000000000) (46916237/10000000000) pt118.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (32730551/39062500) := sin_encl2 _ (4411/2048) (iadd (831700837/1000000000) (32730551/39062500) (imul_nn (1669589759/2000000000) (8348080631/10000000000) pt118.2 hd27.1 (by norm_num)) (imul_nx (-1237617/400000000) (1237617/400000000) pt118.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2729203887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (32730551/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-446155037/5000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-865993533/10000000000) := imul_px (-446155037/5000000000) (-865993533/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (1319519493/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (134658579/1000000000) := imul_nn (1319519493/10000000000) (134658579/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (2289987933/10000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3025936529/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (2966380691/10000000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (739748793/2000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2608231/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (330301/2097152) := rpow_mid 28 (by norm_num) rp241 rp242 h1 h2
  have hx28r : (191036950670545298269/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (191036950670545298269/4096000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2786673/1048576) (2798223/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (2727/1024) (5775/1048576) (by norm_num) hx28
  have hc28r : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8851341011/10000000000) := cos_encl2 _ (2727/1024) (isub (-445109719/500000000) (-8851341011/10000000000) (imul_py (-887683501/1000000000) (-8876700381/10000000000) pt119.1 hd28.1 (by norm_num)) (imul_px (-2535937/1000000000) (2535937/1000000000) pt119.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1163357539/2500000000) := sin_encl2 _ (2727/1024) (iadd (455558253/1000000000) (1163357539/2500000000) (imul_nn (2302235713/5000000000) (230227063/500000000) pt119.2 hd28.1 (by norm_num)) (imul_nx (-763889/156250000) (763889/156250000) pt119.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8851341011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1163357539/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-350523437/2500000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-275210643/2000000000) := imul_px (-350523437/2500000000) (-275210643/2000000000) hp28 hc28 (by norm_num)
  have hi28 : (708223079/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (366457137/5000000000) := imul_nn (708223079/10000000000) (366457137/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (177578837/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (824941657/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (367460377/1000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4431658239/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (2557603/16777216) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2591471/16777216) := rpow_mid 29 (by norm_num) rp295 rp296 h1 h2
  have hx29r : (48262188395246328251/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (188568566479293/4000000000000) := imul_nn (48262188395246328251/1024000000000000000) (188568566479293/4000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3301693/1048576) (3313347/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (1615/512) (5827/1048576) (by norm_num) hx29
  have hc29r : (-2499974747/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2499583167/2500000000) := cos_encl2 _ (1615/512) (isub (-2499974747/2500000000) (-2499583167/2500000000) (imul_py (-399967721/400000000) (-9999038631/10000000000) pt120.1 hd29.1 (by norm_num)) (imul_nx (-705963/10000000000) (705963/10000000000) pt120.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-45651229/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14294143/2000000000) := sin_encl2 _ (1615/512) (iadd (-45651229/2500000000) (-14294143/2000000000) (imul_py (-127038797/10000000000) (-63518417/5000000000) pt120.2 hd29.1 (by norm_num)) (imul_nx (-55566119/10000000000) (55566119/10000000000) pt120.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2499974747/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2499583167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-45651229/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-14294143/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-772310741/5000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-762098003/5000000000) := imul_px (-772310741/5000000000) (-762098003/5000000000) hp29 hc29 (by norm_num)
  have hi29 : (-28205833/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-5447677/5000000000) := imul_px (-28205833/10000000000) (-5447677/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-656727297/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (31421827/2500000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3646397937/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (884152577/2000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (2509625/16777216) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2543195/16777216) := rpow_mid 30 (by norm_num) rp297 rp298 h1 h2
  have hx30r : (389984692978655885149/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (23808381671641399/500000000000000) := imul_nn (389984692978655885149/8192000000000000000) (23808381671641399/500000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (1899627/524288) (1905557/524288) hx30r (by norm_num)
  have hd30 := dtrig _ (929/256) (2965/524288) (by norm_num) hx30
  have hc30r : (-4431210377/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202329309/2500000000) := cos_encl2 _ (929/256) (isub (-4431210377/5000000000) (-2202329309/2500000000) (imul_py (-2208984911/2500000000) (-4417899173/5000000000) pt121.1 hd30.1 (by norm_num)) (imul_nx (-2648111/1000000000) (2648111/1000000000) pt121.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4732508697/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158123559/2500000000) := sin_encl2 _ (929/256) (iadd (-4732508697/10000000000) (-1158123559/2500000000) (imul_py (-4682538907/10000000000) (-2341232013/5000000000) pt121.2 hd30.1 (by norm_num)) (imul_nx (-4996979/1000000000) (4996979/1000000000) pt121.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-4431210377/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2202329309/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4732508697/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1158123559/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-20990953/156250000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-65887221/500000000) := imul_px (-20990953/156250000) (-65887221/500000000) hp30 hc30 (by norm_num)
  have hi30 : (-358691587/5000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-69295307/1000000000) := imul_px (-358691587/5000000000) (-69295307/1000000000) hp30 hs30 (by norm_num)
  have hS30 : (-2000148289/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-149007139/1250000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (2929014763/10000000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (745561963/2000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (616019/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2497357/16777216) := rpow_mid 31 (by norm_num) rp299 rp300 h1 h2
  have hx31r : (393744406853362741539/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (751184700981323/15625000000000) := imul_nn (393744406853362741539/8192000000000000000) (751184700981323/15625000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4280497/1048576) (4292431/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (2093/512) (5967/1048576) (by norm_num) hx31
  have hc31r : (-5893069/10000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5800644011/10000000000) := cos_encl2 _ (2093/512) (isub (-5893069/10000000) (-5800644011/10000000000) (imul_py (-5846903841/10000000000) (-584680917/1000000000) pt122.1 hd31.1 (by norm_num)) (imul_nx (-46165159/10000000000) (46165159/10000000000) pt122.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-8145837527/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4039580843/5000000000) := sin_encl2 _ (2093/512) (iadd (-8145837527/10000000000) (-4039580843/5000000000) (imul_py (-2028141321/2500000000) (-8112433929/10000000000) pt122.2 hd31.1 (by norm_num)) (imul_nx (-33272243/10000000000) (33272243/10000000000) pt122.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-5893069/10000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5800644011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-8145837527/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4039580843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-438603673/5000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-851942759/10000000000) := imul_px (-438603673/5000000000) (-851942759/10000000000) hp31 hc31 (by norm_num)
  have hi31 : (-606270563/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1186589503/10000000000) := imul_px (-606270563/5000000000) (-1186589503/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-575471127/2000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-2043999871/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1716473637/10000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (317652539/1250000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (1210381/8388608) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (1226881/8388608) := rpow_mid 32 (by norm_num) rp301 rp302 h1 h2
  have hx32r : (397384744350810798919/8192000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (24260151319604403/500000000000000) := imul_nn (397384744350810798919/8192000000000000000) (24260151319604403/500000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (2373157/524288) (2379227/524288) hx32r (by norm_num)
  have hd32 := dtrig _ (4641/1024) (3035/524288) (by norm_num) hx32
  have hc32r : (-92442237/500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1734912533/10000000000) := cos_encl2 _ (4641/1024) (isub (-92442237/500000000) (-1734912533/10000000000) (imul_py (-1791893649/10000000000) (-223982953/1250000000) pt123.1 hd32.1 (by norm_num)) (imul_nx (-56951091/10000000000) (56951091/10000000000) pt123.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-9848518943/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4913804131/5000000000) := sin_encl2 _ (4641/1024) (iadd (-9848518943/10000000000) (-4913804131/5000000000) (imul_py (-9838146023/10000000000) (-4918990591/5000000000) pt123.2 hd32.1 (by norm_num)) (imul_nx (-259323/250000000) (259323/250000000) pt123.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-92442237/500000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1734912533/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-9848518943/10000000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-4913804131/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-3380049/125000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-250328203/10000000000) := imul_px (-3380049/125000000) (-250328203/10000000000) hp32 hc32 (by norm_num)
  have hi32 : (-1440401169/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-709006209/5000000000) := imul_px (-1440401169/10000000000) (-709006209/5000000000) hp32 hs32 (by norm_num)
  have hS32 : (-629551911/2000000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-1147164037/5000000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (69018117/2500000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (561603947/5000000000) := SI_step 31 hI31 hi32 (by norm_num)
  have e1 := imul_nx (1012730751/10000000000) (1401736677/10000000000) hM hS32 (by norm_num)
  have e2 := imul_nn (772820929/2000000000) (3931227629/2500000000) hT hI32 (by norm_num)
  have e3 := icmul (-3380049/3906250) (-250328203/312500000) (((32:ℕ)):ℝ) (by positivity) hr32 (by norm_num)
  have hPR : (-944022511/2500000000) ≤ PRe 32 σ t ∧ PRe 32 σ t ≤ (9116144697/10000000000) := iadd (-944022511/2500000000) (9116144697/10000000000) (iadd (1219208849/2500000000) (17126647193/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4406863377/1000000000) (-32113031163/10000000000) hT hS32 (by norm_num)
  have f2 := imul_py (-125044629/2500000000) (-7616257/625000000) hM hI32 (by norm_num)
  have f3 := icmul (-1440401169/312500000) (-709006209/156250000) (((32:ℕ)):ℝ) (by positivity) hi32 (by norm_num)
  have hPI : (714811859/5000000000) ≤ PIm 32 σ t ∧ PIm 32 σ t ≤ (14479984761/10000000000) := isub (714811859/5000000000) (14479984761/10000000000) (isub (-21973386829/5000000000) (-31612852647/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (143/256) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (15/128) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (110496433/10000000000) (60207123/5000000000) hM hr32 (by norm_num)
  have u2 := imul_px (-10082808183/5000000000) (-19847500227/10000000000) hT hi32 (by norm_num)
  have hY := iadd (-20055119933/10000000000) (-19727085981/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23660343/62500000) (-700753957/2000000000) hT hr32 (by norm_num)
  have v2 := imul_nx (625919543/10000000000) (320714323/5000000000) hM hi32 (by norm_num)
  have hYI := isub (-2213541763/5000000000) (-258105583/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-2487487793/10000000000) (-612106323/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962487487793/10000000000) (-980762841179/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15308895111/10000000000) (105/64) hT h2s (by norm_num)
  have g1 := imul_nx (613781499/125000000) (26533215483/5000000000) hw hr32 (by norm_num)
  have g2 := imul_px (-295394771/1250000000) (-2170820337/10000000000) hwi hi32 (by norm_num)
  have hZ := iadd (5842420219/1250000000) (50895610629/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-55453929/1250000000) (-19161241/500000000) hwi hr32 (by norm_num)
  have g4 := imul_nx (13907338879/500000000) (282676927157/10000000000) hw hi32 (by norm_num)
  have hZI := isub (-283120558589/10000000000) (-348162503/12500000) g3 g4 (by norm_num)
  have hPR2 : (6209170033/10000000000) ≤ PRe2 32 σ t ∧ PRe2 32 σ t ≤ (19276245317/10000000000) := PRe2_encl 32 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (137858763/500000000) ≤ PIm2 32 σ t ∧ PIm2 32 σ t ≤ (15968187977/10000000000) := PIm2_encl 32 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6209170033/10000000000)^2 ≤ PRe2 32 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (137858763/500000000)^2 ≤ PIm2 32 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 32 σ t (71/128) (143/256) (14) (1226881/8388608) (6209170033/10000000000) (137858763/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp32.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (57317/4096) ≤ t) (h4 : t ≤ (114661/8192)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57317/4096) ≤ t ∧ t ≤ (114661/8192) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp243 rp244 h1 h2
  have hx2r : (19864558474050502719/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (39738474435142893637/4096000000000000000) := imul_nn (19864558474050502719/2048000000000000000) (39738474435142893637/4096000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3582255/1048576) (3584721/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6999/2048) (1233/1048576) (by norm_num) hx2
  have hc2r : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9618627581/10000000000) := cos_encl2 _ (6999/2048) (isub (-9625040463/10000000000) (-9618627581/10000000000) (imul_py (-9621837349/10000000000) (-1924366139/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1601557/5000000000) (1601557/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67817421/250000000) := sin_encl2 _ (6999/2048) (iadd (-2735326987/10000000000) (-67817421/250000000) (imul_py (-340501607/1250000000) (-2724010971/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11314131/10000000000) (11314131/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9625040463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9618627581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2735326987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-67817421/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-326752693/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3256519103/5000000000) := imul_px (-326752693/500000000) (-3256519103/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-116074247/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-18368419/100000000) := imul_px (-116074247/625000000) (-18368419/100000000) hp2 hs2 (by norm_num)
  have hS2 : (173247307/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1743480897/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-116074247/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-18368419/100000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp245 rp246 h1 h2
  have hx3r : (31484580274768320713/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (125967983631076094339/8192000000000000000) := imul_nn (31484580274768320713/2048000000000000000) (125967983631076094339/8192000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2942937/1048576) (2947111/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (719/256) (2087/1048576) (by norm_num) hx3
  have hc3r : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4722069263/5000000000) := cos_encl2 _ (719/256) (isub (-4728584549/5000000000) (-4722069263/5000000000) (imul_py (-2362665793/2500000000) (-2362661113/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-3252963/5000000000) (3252963/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (821899099/2500000000) := sin_encl2 _ (719/256) (iadd (406246283/1250000000) (821899099/2500000000) (imul_nn (817195023/2500000000) (408598321/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-4702457/2500000000) (4702457/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4728584549/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4722069263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (406246283/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (821899099/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2559848873/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2545373657/5000000000) := imul_px (-2559848873/5000000000) (-2545373657/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (27372761/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (444940227/2500000000) := imul_nn (27372761/156250000) (444940227/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-827375803/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-20047319/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6583203/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1783781/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp247 rp248 h1 h2
  have hx4r : (39729116948127657843/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7947694887023487779/409600000000000000) := imul_nn (39729116948127657843/2048000000000000000) (7947694887023487779/409600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (576113/1048576) (581007/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (565/1024) (2447/1048576) (by norm_num) hx4
  have hc4r : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (852827679/1000000000) := cos_encl2 _ (565/1024) (isub (4251894203/5000000000) (852827679/1000000000) (imul_nn (8516021003/10000000000) (8516044193/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12232597/10000000000) (12232597/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (263086169/500000000) := sin_encl2 _ (565/1024) (iadd (5221962323/10000000000) (263086169/500000000) (imul_nn (2620917857/5000000000) (5241849989/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-19873391/10000000000) (19873391/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4251894203/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (852827679/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5221962323/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (263086169/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (974750733/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3931465667/10000000000) := imul_nn (974750733/2500000000) (3931465667/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1197139759/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (606402833/2500000000) := imul_nn (1197139759/5000000000) (606402833/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1122125663/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2327680147/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (228894827/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (118426517/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp249 rp250 h1 h2
  have hx5r : (92248152826931832939/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (18453976047770838839/819200000000000000) := imul_nn (92248152826931832939/4096000000000000000) (18453976047770838839/819200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (962583/262144) (964073/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3763/1024) (745/262144) (by norm_num) hx5
  have hc5r : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1719461571/2000000000) := cos_encl2 _ (3763/1024) (isub (-2156558503/2500000000) (-1719461571/2000000000) (imul_py (-8611788323/10000000000) (-1076469193/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-14445689/10000000000) (14445689/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2529263073/5000000000) := sin_encl2 _ (3763/1024) (iadd (-510749521/1000000000) (-2529263073/5000000000) (imul_py (-2541510471/5000000000) (-2541500207/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6118567/2500000000) (6118567/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2156558503/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1719461571/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-510749521/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2529263073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1755299049/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3476895727/10000000000) := imul_px (-1755299049/5000000000) (-3476895727/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-259823159/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1022876477/5000000000) := imul_px (-259823159/1250000000) (-1022876477/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-316586693/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-57460779/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (105181499/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (161388693/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp251 rp252 h1 h2
  have hx6r : (102698277497690894357/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (41088986500252012529/1638400000000000000) := imul_nn (102698277497690894357/4096000000000000000) (41088986500252012529/1638400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1631315/262144) (1632941/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12751/2048) (813/262144) (by norm_num) hx6
  have hc6r : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9985466303/10000000000) := cos_encl2 _ (12751/2048) (isub (1247734723/1250000000) (9985466303/10000000000) (imul_nn (2495912009/2500000000) (9983696051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-442563/2500000000) (442563/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1349587/25000000) := sin_encl2 _ (12751/2048) (iadd (-601763397/10000000000) (-1349587/25000000) (imul_py (-71350059/1250000000) (-22831909/400000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-1238517/400000000) (1238517/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1247734723/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9985466303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-601763397/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1349587/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3643359307/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3670270783/10000000000) := imul_nn (3643359307/10000000000) (3670270783/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-8847397/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-197038291/10000000000) := imul_px (-8847397/400000000) (-197038291/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (475402507/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2521055203/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-10821927/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (25147819/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp253 rp254 h1 h2
  have hx7r : (111533732013349841143/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (55780000900233351711/2048000000000000000) := imul_nn (111533732013349841143/4096000000000000000) (55780000900233351711/2048000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2199043/1048576) (2206205/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2151/1024) (3581/1048576) (by norm_num) hx7
  have hc7r : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024019153/10000000000) := cos_encl2 _ (2151/1024) (isub (-508298747/1000000000) (-5024019153/10000000000) (imul_py (-5053518047/10000000000) (-78960759/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-29469423/10000000000) (29469423/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2161598103/2500000000) := sin_encl2 _ (2151/1024) (iadd (134559773/156250000) (2161598103/2500000000) (imul_nn (8629083781/10000000000) (8629134103/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17258309/10000000000) (17258309/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-508298747/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-5024019153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (134559773/156250000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2161598103/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1714165389/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1681448117/10000000000) := imul_px (-1714165389/10000000000) (-1681448117/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (36027773/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (583174627/2000000000) := imul_nn (36027773/125000000) (583174627/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (331423573/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (419803543/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2871399913/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (304161223/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp255 rp256 h1 h2
  have hx8r : (119187350844409568617/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (238430846610653838547/8192000000000000000) := imul_nn (119187350844409568617/4096000000000000000) (238430846610653838547/8192000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4158369/1048576) (4165727/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (8129/2048) (3679/1048576) (by norm_num) hx8
  have hc8r : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6740235883/10000000000) := cos_encl2 _ (8129/2048) (isub (-424496721/625000000) (-6740235883/10000000000) (imul_py (-6766112533/10000000000) (-3383035443/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-25835003/10000000000) (25835003/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3669809749/5000000000) := sin_encl2 _ (8129/2048) (iadd (-7387143551/10000000000) (-3669809749/5000000000) (imul_py (-3681702093/5000000000) (-7363358863/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-4747873/2000000000) (4747873/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-424496721/625000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6740235883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7387143551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3669809749/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-33216523/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2092602767/10000000000) := imul_px (-33216523/156250000) (-2092602767/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-144509493/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-455737999/2000000000) := imul_px (-144509493/625000000) (-455737999/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-731505163/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1252995681/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (22369921/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (152584447/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp257 rp258 h1 h2
  have hx9r : (31484580274781618257/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (251935967262050484371/8192000000000000000) := imul_nn (31484580274781618257/1024000000000000000) (251935967262050484371/8192000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2943309/524288) (2947251/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11505/2048) (1971/524288) (by norm_num) hx9
  have hc9r : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (986154431/1250000000) := cos_encl2 _ (11505/2048) (isub (7842754473/10000000000) (986154431/1250000000) (imul_nn (7865967167/10000000000) (3933011377/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-11606347/5000000000) (11606347/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536246259/2500000000) := sin_encl2 _ (11505/2048) (iadd (-3102085737/5000000000) (-1536246259/2500000000) (imul_py (-771825009/1250000000) (-3087278219/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14785701/5000000000) (14785701/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (7842754473/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (986154431/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3102085737/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1536246259/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (569700971/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1156035787/5000000000) := imul_nn (569700971/2500000000) (1156035787/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1818235569/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1785497151/10000000000) := imul_px (-1818235569/10000000000) (-1785497151/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (407896779/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1059075893/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-157373443/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-255643729/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp259 rp260 h1 h2
  have hx10r : (13197726977508608587/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (132008354673946293009/4096000000000000000) := imul_nn (13197726977508608587/409600000000000000) (132008354673946293009/4096000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (422095/524288) (426289/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1657/2048) (2097/524288) (by norm_num) hx10
  have hc10r : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3465287107/5000000000) := cos_encl2 _ (1657/2048) (isub (6872630887/10000000000) (3465287107/5000000000) (imul_nn (6901574947/10000000000) (3450815077/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1447203/500000000) (1447203/500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7264143833/10000000000) := sin_encl2 _ (1657/2048) (iadd (1802219227/2500000000) (7264143833/10000000000) (imul_nn (1809120357/2500000000) (7236539313/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-690113/250000000) (690113/250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6872630887/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (3465287107/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1802219227/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (7264143833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1882013601/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1915030521/10000000000) := imul_nn (1882013601/10000000000) (1915030521/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (246761477/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2007201239/10000000000) := imul_nn (246761477/1250000000) (2007201239/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2697807159/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1487053207/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (44694017/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (984626323/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp261 rp262 h1 h2
  have hx11r : (68720081675465262289/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (274945069874436294843/8192000000000000000) := imul_nn (68720081675465262289/2048000000000000000) (274945069874436294843/8192000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1121161/524288) (1125495/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1097/512) (2167/524288) (by norm_num) hx11
  have hc11r : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1075301761/2000000000) := cos_encl2 _ (1097/512) (isub (-5446070751/10000000000) (-1075301761/2000000000) (imul_py (-541131289/1000000000) (-2705633333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-34757861/10000000000) (34757861/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (843174741/1000000000) := sin_encl2 _ (1097/512) (iadd (1677388647/2000000000) (843174741/1000000000) (imul_nn (4204654703/5000000000) (8409381239/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22366171/10000000000) (22366171/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-5446070751/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1075301761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1677388647/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (843174741/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-71340823/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-697728993/5000000000) := imul_px (-71340823/500000000) (-697728993/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1088403957/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1104517049/5000000000) := imul_nn (1088403957/5000000000) (1104517049/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1270990699/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (394662107/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1445956093/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3193660421/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp263 rp264 h1 h2
  have hx12r : (142427394445845089971/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (284921881371444260273/8192000000000000000) := imul_nn (142427394445845089971/4096000000000000000) (284921881371444260273/8192000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1759573/524288) (1764011/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3441/1024) (2219/524288) (by norm_num) hx12
  have hc12r : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9752402877/10000000000) := cos_encl2 _ (3441/1024) (isub (-4885430251/5000000000) (-9752402877/10000000000) (imul_py (-4880837703/5000000000) (-9761587973/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-1148137/1250000000) (1148137/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1064423979/5000000000) := sin_encl2 _ (3441/1024) (iadd (-2211498157/10000000000) (-1064423979/5000000000) (imul_py (-2170182777/10000000000) (-1085081669/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-2065769/500000000) (2065769/500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4885430251/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9752402877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-2211498157/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1064423979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-152401469/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-482060933/2000000000) := imul_px (-152401469/625000000) (-482060933/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-551903191/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-1315361/25000000) := imul_px (-551903191/10000000000) (-1315361/25000000) hp12 hs12 (by norm_num)
  have hS12 : (-233486561/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-831656237/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (468001799/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2667516021/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp265 rp266 h1 h2
  have hx13r : (147015202321569152883/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (29409965827599968623/819200000000000000) := imul_nn (147015202321569152883/4096000000000000000) (29409965827599968623/819200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4693447/1048576) (4702777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1147/256) (4665/1048576) (by norm_num) hx13
  have hc13r : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2255147113/10000000000) := cos_encl2 _ (1147/256) (isub (-2341765457/10000000000) (-2255147113/10000000000) (imul_py (-2298467659/10000000000) (-2298444911/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-21648899/5000000000) (21648899/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4860973181/5000000000) := sin_encl2 _ (1147/256) (iadd (-9742493941/10000000000) (-4860973181/5000000000) (imul_py (-9732268309/10000000000) (-4866085997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-319551/312500000) (319551/312500000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2341765457/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2255147113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9742493941/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4860973181/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-22354339/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-133205303/2500000000) := imul_px (-22354339/400000000) (-133205303/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2325030153/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1148496969/5000000000) := imul_px (-2325030153/10000000000) (-1148496969/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-21578641/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1364477449/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7489421/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (370522083/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp267 rp268 h1 h2
  have hx14r : (1890785612018799743/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (37824619058889700559/1024000000000000000) := imul_nn (1890785612018799743/51200000000000000) (37824619058889700559/1024000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5781299/1048576) (5790925/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (11301/2048) (4813/1048576) (by norm_num) hx14
  have hc14r : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1448958343/2000000000) := cos_encl2 _ (11301/2048) (isub (3590566241/5000000000) (1448958343/2000000000) (imul_nn (3606462053/5000000000) (7213000091/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3973953/1250000000) (3973953/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6731491/9765625) := sin_encl2 _ (11301/2048) (iadd (-1739833897/2500000000) (-6731491/9765625) (imul_py (-1731556917/2500000000) (-432884669/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-413849/125000000) (413849/125000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3590566241/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1448958343/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1739833897/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-6731491/9765625) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (406851267/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (331769361/2000000000) := imul_nn (406851267/2500000000) (331769361/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-796742823/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1562118413/10000000000) := imul_px (-796742823/5000000000) (-1562118413/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-24721553/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (73592339/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-394626701/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-119159633/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp269 rp270 h1 h2
  have hx15r : (155217313376521549907/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1212920875424542999/32000000000000000) := imul_nn (155217313376521549907/4096000000000000000) (1212920875424542999/32000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (25653/131072) (26827/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (205/1024) (587/131072) (by norm_num) hx15
  have hc15r : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1961836691/2000000000) := cos_encl2 _ (205/1024) (isub (2447818349/2500000000) (1961836691/2000000000) (imul_nn (1960035857/2000000000) (4900138783/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_px (-8905889/10000000000) (8905889/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016248781/5000000000) := sin_encl2 _ (205/1024) (iadd (97234871/500000000) (1016248781/5000000000) (imul_nn (1988587519/10000000000) (1988607463/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-43890099/10000000000) (43890099/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2447818349/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1961836691/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (97234871/500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (1016248781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2134457863/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (17288843/80000000) := imul_nn (2134457863/10000000000) (17288843/80000000) hp15 hc15 (by norm_num)
  have hi15 : (84787229/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (44778869/1000000000) := imul_nn (84787229/2000000000) (44778869/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (2035571651/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2455474731/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1154570659/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-18595191/250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp271 rp272 h1 h2
  have hx16r : (79458233896281853457/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (79476948870209537709/2048000000000000000) := imul_nn (79458233896281853457/2048000000000000000) (79476948870209537709/2048000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1152227/1048576) (1162013/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (565/512) (4893/1048576) (by norm_num) hx16
  have hc16r : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4546262557/10000000000) := cos_encl2 _ (565/512) (isub (4462891877/10000000000) (4546262557/10000000000) (imul_nn (900910539/2000000000) (4504601739/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20830409/5000000000) (20830409/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (279655787/312500000) := sin_encl2 _ (565/512) (iadd (8906848077/10000000000) (279655787/312500000) (imul_nn (8927868029/10000000000) (557997827/625000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-1313747/625000000) (1313747/625000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4462891877/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4546262557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8906848077/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (279655787/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (46910343/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (966141927/10000000000) := imul_nn (46910343/500000000) (966141927/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1872432987/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1901779687/10000000000) := imul_nn (1872432987/10000000000) (1901779687/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2973778511/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1710808329/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (89732791/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1157972047/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp273 rp274 h1 h2
  have hx17r : (40597822310304063623/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (324859075242932404371/8192000000000000000) := imul_nn (40597822310304063623/1024000000000000000) (324859075242932404371/8192000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1020671/524288) (1025793/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3997/2048) (2561/524288) (by norm_num) hx17
  have hc17r : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3671834041/10000000000) := cos_encl2 _ (3997/2048) (isub (-1881286193/5000000000) (-3671834041/10000000000) (imul_py (-929306347/2500000000) (-3717181039/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-22673499/5000000000) (22673499/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9301596377/10000000000) := sin_encl2 _ (3997/2048) (iadd (2316292603/2500000000) (9301596377/10000000000) (imul_nn (9283328017/10000000000) (2320859693/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-3631521/2000000000) (3631521/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1881286193/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3671834041/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2316292603/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9301596377/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-386486249/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-373014097/5000000000) := imul_px (-386486249/5000000000) (-373014097/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1882459359/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (477723579/2500000000) := imul_nn (1882459359/10000000000) (477723579/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2200806013/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (167224279/625000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2600321687/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3068866363/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp275 rp276 h1 h2
  have hx18r : (20708429755910069251/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16570645806611739833/409600000000000000) := imul_nn (20708429755910069251/512000000000000000) (16570645806611739833/409600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2880475/1048576) (2890789/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (1409/512) (5157/1048576) (by norm_num) hx18
  have hc18r : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9231666951/10000000000) := cos_encl2 _ (1409/512) (isub (-289660691/312500000) (-9231666951/10000000000) (imul_py (-9250460469/10000000000) (-4625174297/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-18681643/10000000000) (18681643/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (961011137/2500000000) := sin_encl2 _ (1409/512) (iadd (750601851/2000000000) (961011137/2500000000) (imul_nn (3798503931/10000000000) (237409367/625000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-11373669/2500000000) (11373669/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-289660691/312500000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9231666951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (750601851/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (961011137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-14755113/80000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-14530449/80000000) := imul_px (-14755113/80000000) (-14530449/80000000) hp18 hc18 (by norm_num)
  have hi18 : (46149667/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (764894299/10000000000) := imul_nn (46149667/625000000) (764894299/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (44552111/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (859282339/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3338716359/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1916880331/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp277 rp278 h1 h2
  have hx19r : (168766408968828906183/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (42201539723788239137/1024000000000000000) := imul_nn (168766408968828906183/4096000000000000000) (42201539723788239137/1024000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1836719/524288) (1842001/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (7185/2048) (2641/524288) (by norm_num) hx19
  have hc19r : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1164618427/1250000000) := cos_encl2 _ (7185/2048) (isub (-4676593911/5000000000) (-1164618427/1250000000) (imul_py (-4667563419/5000000000) (-23337521/25000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-2257623/1250000000) (2257623/1250000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3538374359/10000000000) := sin_encl2 _ (7185/2048) (iadd (-227029229/625000000) (-3538374359/10000000000) (imul_py (-3585443757/10000000000) (-1792699133/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-47023907/10000000000) (47023907/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4676593911/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1164618427/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-227029229/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3538374359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-902872051/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1778174581/10000000000) := imul_px (-902872051/5000000000) (-1778174581/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-701291067/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-337656051/5000000000) := imul_px (-701291067/10000000000) (-337656051/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-724663607/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-459446121/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (659356323/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (39480607/125000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp279 rp280 h1 h2
  have hx20r : (171706386723240109533/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (343493658218076898307/8192000000000000000) := imul_nn (171706386723240109533/4096000000000000000) (343493658218076898307/8192000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2213223/524288) (2218649/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (541/128) (2713/524288) (by norm_num) hx20
  have hc20r : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1155893097/2500000000) := cos_encl2 _ (541/128) (isub (-4715152429/10000000000) (-1155893097/2500000000) (imul_py (-4669393667/10000000000) (-93386623/200000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-22879381/5000000000) (22879381/5000000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8818612539/10000000000) := sin_encl2 _ (541/128) (iadd (-8867055767/10000000000) (-8818612539/10000000000) (imul_py (-176857867/200000000) (-2210693739/2500000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-24162417/10000000000) (24162417/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4715152429/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1155893097/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-8867055767/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8818612539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-221150997/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-857329967/10000000000) := imul_px (-221150997/2500000000) (-857329967/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-831768751/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1635198969/10000000000) := imul_px (-831768751/5000000000) (-1635198969/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1166965601/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1776222209/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (97388779/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1523249591/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp281 rp282 h1 h2
  have hx21r : (174502892562939443477/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (2181799920199426597/51200000000000000) := imul_nn (174502892562939443477/4096000000000000000) (2181799920199426597/51200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (321397/65536) (322059/65536) hx21r (by norm_num)
  have hd21 := dtrig _ (5027/1024) (331/65536) (by norm_num) hx21
  have hc21r : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (400952339/2000000000) := cos_encl2 _ (5027/1024) (isub (1905673213/10000000000) (400952339/2000000000) (imul_nn (244400623/1250000000) (488807481/2500000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-49531771/10000000000) (49531771/10000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9796990891/10000000000) := sin_encl2 _ (5027/1024) (iadd (-9816866377/10000000000) (-9796990891/10000000000) (imul_py (-9806991177/10000000000) (-9806866091/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_px (-1543/1562500) (1543/1562500) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (1905673213/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (400952339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9816866377/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9796990891/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (343795173/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (365998789/10000000000) := imul_nn (343795173/10000000000) (365998789/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1792213613/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1767437439/10000000000) := imul_px (-1792213613/10000000000) (-1767437439/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1990136029/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-70511171/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-818325823/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-30523481/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp283 rp284 h1 h2
  have hx22r : (177169280299084548241/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (354422018744620721793/8192000000000000000) := imul_nn (177169280299084548241/4096000000000000000) (354422018744620721793/8192000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5824645/1048576) (5835643/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (11387/2048) (5499/1048576) (by norm_num) hx22
  have hc22r : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1883026607/2500000000) := cos_encl2 _ (11387/2048) (isub (7462597487/10000000000) (1883026607/2500000000) (imul_nn (937162551/1250000000) (7497403507/10000000000) pt60.1 hd22.1 (by norm_num)) (imul_nx (-34702921/10000000000) (34702921/10000000000) pt60.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6577911967/10000000000) := sin_encl2 _ (11387/2048) (iadd (-3328319779/5000000000) (-6577911967/10000000000) (imul_py (-6617321261/10000000000) (-827153783/1250000000) pt60.2 hd22.1 (by norm_num)) (imul_px (-39318297/10000000000) (39318297/10000000000) pt60.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (7462597487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1883026607/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-3328319779/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-6577911967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1311525837/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1339824479/10000000000) := imul_nn (1311525837/10000000000) (1339824479/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-296023719/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-5780227/50000000) := imul_px (-296023719/2500000000) (-5780227/50000000) hp22 hs22 (by norm_num)
  have hS22 : (-42413137/625000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-70398941/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2002420699/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-43757289/312500000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1455585/8388608) := rpow_mid 23 (by norm_num) rp285 rp286 h1 h2
  have hx23r : (89858560987178491651/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (359518902292755119067/8192000000000000000) := imul_nn (89858560987178491651/2048000000000000000) (359518902292755119067/8192000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (1619205/262144) (1622011/262144) hx23r (by norm_num)
  have hd23 := dtrig _ (12661/2048) (1403/262144) (by norm_num) hx23
  have hc23r : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954380819/10000000000) := cos_encl2 _ (12661/2048) (isub (994343961/1000000000) (9954380819/10000000000) (imul_nn (9948838969/10000000000) (497449073/500000000) pt63.1 hd23.1 (by norm_num)) (imul_nx (-5399359/10000000000) (5399359/10000000000) pt63.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-23889581/250000000) := sin_encl2 _ (12661/2048) (iadd (-132761499/1250000000) (-23889581/250000000) (imul_py (-1008844841/10000000000) (-1008830391/10000000000) pt63.2 hd23.1 (by norm_num)) (imul_px (-53247151/10000000000) (53247151/10000000000) pt63.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (994343961/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9954380819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-132761499/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-23889581/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (852186017/5000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (431819183/2500000000) := imul_nn (852186017/5000000000) (431819183/2500000000) hp23 hc23 (by norm_num)
  have hi23 : (-18429341/1000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-40948339/2500000000) := imul_px (-18429341/1000000000) (-40948339/2500000000) hp23 hs23 (by norm_num)
  have hS23 : (512880921/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1656877791/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2186714109/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-391006651/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1421389/8388608) := rpow_mid 24 (by norm_num) rp287 rp288 h1 h2
  have hx24r : (182156511393999056317/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (364398830241628687223/8192000000000000000) := imul_nn (182156511393999056317/4096000000000000000) (364398830241628687223/8192000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (513033/1048576) (524279/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1013/2048) (5623/1048576) (by norm_num) hx24
  have hc24r : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1103363177/1250000000) := cos_encl2 _ (1013/2048) (isub (1755173329/2000000000) (1103363177/1250000000) (imul_nn (1760264551/2000000000) (4400724653/5000000000) pt66.1 hd24.1 (by norm_num)) (imul_px (-2545611/1000000000) (2545611/1000000000) pt66.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4794248543/10000000000) := sin_encl2 _ (1013/2048) (iadd (939956911/2000000000) (4794248543/10000000000) (imul_nn (4746982421/10000000000) (4747050677/10000000000) pt66.2 hd24.1 (by norm_num)) (imul_px (-23598933/5000000000) (23598933/5000000000) pt66.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (1755173329/2000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (1103363177/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (939956911/2000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4794248543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1468658493/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (149565533/1000000000) := imul_nn (1468658493/10000000000) (149565533/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (393259081/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (812350767/10000000000) := imul_nn (393259081/5000000000) (812350767/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (498884067/2000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3152533121/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1400195947/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-751675837/10000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (43417/262144) := rpow_mid 25 (by norm_num) rp289 rp290 h1 h2
  have hx25r : (23062038206739564019/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (369079520955315760439/8192000000000000000) := imul_nn (23062038206739564019/512000000000000000) (369079520955315760439/8192000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (69499/65536) (70213/65536) hx25r (by norm_num)
  have hd25 := dtrig _ (2183/2048) (357/65536) (by norm_num) hx25
  have hc25r : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442343571/5000000000) := cos_encl2 _ (2183/2048) (isub (1197315167/2500000000) (2442343571/5000000000) (imul_nn (4836938021/10000000000) (4837009789/10000000000) pt69.1 hd25.1 (by norm_num)) (imul_px (-47677353/10000000000) (47677353/10000000000) pt69.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8778682261/10000000000) := sin_encl2 _ (2183/2048) (iadd (1745170853/2000000000) (8778682261/10000000000) (imul_nn (8752203333/10000000000) (8752333193/10000000000) pt69.2 hd25.1 (by norm_num)) (imul_px (-6587267/2500000000) (6587267/2500000000) pt69.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (1197315167/2500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (2442343571/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (1745170853/2000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8778682261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (391648831/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (101126891/1250000000) := imul_nn (391648831/5000000000) (101126891/1250000000) hp25 hc25 (by norm_num)
  have hi25 : (713569559/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1453949157/10000000000) := imul_nn (713569559/5000000000) (1453949157/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (3277717997/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (3961548249/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (26943171/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (17556833/250000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2718473/16777216) := rpow_mid 26 (by norm_num) rp291 rp292 h1 h2
  have hx26r : (186744319269723119229/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (373576607146184227841/8192000000000000000) := imul_nn (186744319269723119229/4096000000000000000) (373576607146184227841/8192000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1687333/1048576) (1699035/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3307/2048) (5851/1048576) (by norm_num) hx26
  have hc26r : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-47950469/1250000000) := cos_encl2 _ (3307/2048) (isub (-495101799/10000000000) (-47950469/1250000000) (imul_py (-109839049/2500000000) (-87869871/2000000000) pt72.1 hd26.1 (by norm_num)) (imul_px (-55745603/10000000000) (55745603/10000000000) pt72.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (999279523/1000000000) := sin_encl2 _ (3307/2048) (iadd (998773653/1000000000) (999279523/1000000000) (imul_nn (1998037623/2000000000) (1998068729/2000000000) pt72.2 hd26.1 (by norm_num)) (imul_nx (-490317/2000000000) (490317/2000000000) pt72.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-495101799/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-47950469/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (998773653/1000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (999279523/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-2506973/312500000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-1917829/312500000) := imul_px (-2506973/312500000) (-1917829/312500000) hp26 hc26 (by norm_num)
  have hi26 : (199734969/1250000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (1619168761/10000000000) := imul_nn (199734969/1250000000) (1619168761/10000000000) hp26 hs26 (by norm_num)
  have hS26 : (3197494861/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (3900177721/10000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1624822923/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2321442081/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1313855/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2661763/16777216) := rpow_mid 27 (by norm_num) rp293 rp294 h1 h2
  have hx27r : (23613435206089495091/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (377903950893025562369/8192000000000000000) := imul_nn (23613435206089495091/512000000000000000) (377903950893025562369/8192000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2241401/1048576) (2252935/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4389/2048) (5767/1048576) (by norm_num) hx27
  have hc27r : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-536910077/1000000000) := cos_encl2 _ (4389/2048) (isub (-5461654101/10000000000) (-536910077/1000000000) (imul_py (-1353854597/2500000000) (-5415336483/10000000000) pt75.1 hd27.1 (by norm_num)) (imul_px (-46235713/10000000000) (46235713/10000000000) pt75.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1054565241/1250000000) := sin_encl2 _ (4389/2048) (iadd (4188413457/5000000000) (1054565241/1250000000) (imul_nn (262706589/312500000) (4203368997/5000000000) pt75.2 hd27.1 (by norm_num)) (imul_nx (-14891967/5000000000) (14891967/5000000000) pt75.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-5461654101/10000000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-536910077/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (4188413457/5000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (1054565241/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-866510201/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-840928541/10000000000) := imul_px (-866510201/10000000000) (-840928541/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (656004901/5000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (133848321/1000000000) := imul_nn (656004901/5000000000) (133848321/1000000000) hp27 hs27 (by norm_num)
  have hS27 : (116549233/500000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (152962459/500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (117473309/400000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3659925291/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2574501/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (652059/4194304) := rpow_mid 28 (by norm_num) rp303 rp304 h1 h2
  have hx28r : (95495982954828972893/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (47759237667662782593/1024000000000000000) := imul_nn (95495982954828972893/2048000000000000000) (47759237667662782593/1024000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (21677/8192) (21771/8192) hx28r (by norm_num)
  have hd28 := dtrig _ (5431/2048) (47/8192) (by norm_num) hx28
  have hc28r : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8797431983/10000000000) := cos_encl2 _ (5431/2048) (isub (-4425776547/5000000000) (-8797431983/10000000000) (imul_py (-4412282579/5000000000) (-8824419919/10000000000) pt78.1 hd28.1 (by norm_num)) (imul_px (-843373/312500000) (843373/312500000) pt78.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (950913807/2000000000) := sin_encl2 _ (5431/2048) (iadd (2326616587/5000000000) (950913807/2000000000) (imul_nn (2351931197/5000000000) (940787963/2000000000) pt78.2 hd28.1 (by norm_num)) (imul_nx (-2531461/500000000) (2531461/500000000) pt78.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-4425776547/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8797431983/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (2326616587/5000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (950913807/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-55043553/400000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-674992723/5000000000) := imul_px (-55043553/400000000) (-674992723/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (714048949/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (739159473/10000000000) := imul_nn (714048949/10000000000) (739159473/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (190979167/2000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (854631867/5000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1825440837/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (1099771191/2500000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1262091/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (319701/2097152) := rpow_mid 29 (by norm_num) rp305 rp306 h1 h2
  have hx29r : (24125411885910063547/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (3088780057297459239/65536000000000000) := imul_nn (24125411885910063547/512000000000000000) (3088780057297459239/65536000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (1644889/524288) (1650855/524288) hx29r (by norm_num)
  have hd29 := dtrig _ (6437/2048) (2983/524288) (by norm_num) hx29
  have hc29r : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999974343/1000000000) := cos_encl2 _ (6437/2048) (isub (-312502281/312500000) (-999974343/1000000000) (imul_py (-9999989141/10000000000) (-9999827281/10000000000) pt81.1 hd29.1 (by norm_num)) (imul_nx (-83851/10000000000) (83851/10000000000) pt81.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (21079433/5000000000) := sin_encl2 _ (6437/2048) (iadd (-7163367/1000000000) (21079433/5000000000) (imul_py (-7368761/5000000000) (-7368641/5000000000) pt81.2 hd29.1 (by norm_num)) (imul_nx (-14224037/2500000000) (14224037/2500000000) pt81.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-312502281/312500000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-999974343/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-7163367/1000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (21079433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1524464291/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-188061389/1250000000) := imul_px (-1524464291/10000000000) (-188061389/1250000000) hp29 hc29 (by norm_num)
  have hi29 : (-5460109/5000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (3213461/5000000000) := imul_px (-5460109/5000000000) (3213461/5000000000) hp29 hs29 (by norm_num)
  have hS29 : (-71196057/1250000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (102386311/5000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (227497591/625000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2202755843/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have e1 := imul_nx (-22596979/2500000000) (251411077/10000000000) hM hS29 (by norm_num)
  have e2 := imul_nn (50935466497/10000000000) (12332528697/2000000000) hT hI29 (by norm_num)
  have e3 := icmul (-44209464439/10000000000) (-5453780281/1250000000) (((29:ℕ)):ℝ) (by positivity) hr29 (by norm_num)
  have hPR : (3317807071/5000000000) ≤ PRe 29 σ t ∧ PRe 29 σ t ≤ (9141906157/5000000000) := iadd (3317807071/5000000000) (9141906157/5000000000) (iadd (50845078581/10000000000) (30957027281/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1594416229/2000000000) (2866141799/10000000000) hT hS29 (by norm_num)
  have f2 := imul_py (-1944620393/10000000000) (-1592483137/10000000000) hM hI29 (by norm_num)
  have f3 := icmul (-158343161/5000000000) (93190369/5000000000) (((29:ℕ)):ℝ) (by positivity) hi29 (by norm_num)
  have hPI : (-3282989373/5000000000) ≤ PIm 29 σ t ∧ PIm 29 σ t ≤ (2563724257/5000000000) := isub (-3282989373/5000000000) (2563724257/5000000000) (isub (-797449751/1250000000) (300672637/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (658214861/10000000000) (336454033/5000000000) hM hr29 (by norm_num)
  have u2 := imul_px (-152847061/10000000000) (44977863/5000000000) hT hi29 (by norm_num)
  have hY := iadd (2526839/50000000) (47678987/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4267495119/2000000000) (-5263239567/2500000000) hT hr29 (by norm_num)
  have v2 := imul_nx (-709221/2500000000) (4820253/10000000000) hM hi29 (by norm_num)
  have hYI := isub (-2667786981/1250000000) (-2631265173/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-245195020903/1250000000) (-245074822381/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (8199262619/5000000000) (17495880127/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (294970313637/10000000000) (299032842959/10000000000) hw hr29 (by norm_num)
  have g2 := imul_px (-19105883/10000000000) (5622233/5000000000) hwi hi29 (by norm_num)
  have hZ := iadd (147475603877/5000000000) (11961763497/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-53343689/200000000) (-2467143547/10000000000) hwi hr29 (by norm_num)
  have g4 := imul_nx (-63033971/500000000) (428413293/2000000000) hw hi29 (by norm_num)
  have hZI := isub (-961850183/2000000000) (-1206464127/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7101743187/10000000000) ≤ PRe2 29 σ t ∧ PRe2 29 σ t ≤ (3778090101/2000000000) := PRe2_encl 29 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3945262259/10000000000) ≤ PIm2 29 σ t ∧ PIm2 29 σ t ≤ (3948782397/2500000000) := PIm2_encl 29 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7101743187/10000000000)^2 ≤ PRe2 29 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3945262259/10000000000)^2 ≤ PIm2 29 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 29 σ t (143/256) (9/16) (114661/8192) (319701/2097152) (7101743187/10000000000) (3945262259/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp29.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (143/256) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (114661/8192) ≤ t) (h4 : t ≤ (14)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (114661/8192) ≤ t ∧ t ≤ (14) := ⟨h3, h4⟩
  have hM : (-113/256) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5695561/8388608) := rpow_mid 2 (by norm_num) rp243 rp244 h1 h2
  have hx2r : (39738474435038552127/4096000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2426015131962919/250000000000000) := imul_nn (39738474435038552127/4096000000000000000) (2426015131962919/250000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3584651/1048576) (3587445/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1751/512) (1397/1048576) (by norm_num) hx2
  have hc2r : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4805744641/5000000000) := cos_encl2 _ (1751/512) (isub (-9618818701/10000000000) (-4805744641/5000000000) (imul_py (-9615158259/10000000000) (-2403787431/2500000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-1830221/5000000000) (1830221/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109387319/400000000) := sin_encl2 _ (1751/512) (iadd (-2760305641/10000000000) (-109387319/400000000) (imul_py (-343436941/1250000000) (-85859159/312500000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-12810113/10000000000) (12810113/10000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9618818701/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4805744641/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2760305641/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-109387319/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6530829509/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6508204667/10000000000) := imul_px (-6530829509/10000000000) (-6508204667/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-937073777/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-925864659/5000000000) := imul_px (-937073777/5000000000) (-925864659/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3469170491/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3491795333/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-937073777/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-925864659/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9082451/16777216) := rpow_mid 3 (by norm_num) rp245 rp246 h1 h2
  have hx3r : (62983991815433648329/4096000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7690286020682993/500000000000000) := imul_nn (62983991815433648329/4096000000000000000) (7690286020682993/500000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2947105/1048576) (2951135/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (45/16) (2015/1048576) (by norm_num) hx3
  have hc3r : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2364282943/2500000000) := cos_encl2 _ (45/16) (isub (-4734785111/5000000000) (-2364282943/2500000000) (imul_py (-4731679867/5000000000) (-473167113/500000000) pt94.1 hd3.1 (by norm_num)) (imul_px (-776311/1250000000) (776311/1250000000) pt94.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3250030371/10000000000) := sin_encl2 _ (45/16) (iadd (16068269/50000000) (3250030371/10000000000) (imul_nn (3231839101/10000000000) (323184507/1000000000) pt94.2 hd3.1 (by norm_num)) (imul_nx (-18185301/10000000000) (18185301/10000000000) pt94.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4734785111/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2364282943/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (16068269/50000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3250030371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1281602793/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1274437791/2500000000) := imul_px (-1281602793/2500000000) (-1274437791/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (866140379/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (351884861/2000000000) := imul_nn (866140379/5000000000) (351884861/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1657240681/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1605955831/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-35466699/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-92305013/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7734159/16777216) := rpow_mid 4 (by norm_num) rp247 rp248 h1 h2
  have hx4r : (79476948870130421619/4096000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485203026392273/25000000000000) := imul_nn (79476948870130421619/4096000000000000000) (485203026392273/25000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (580633/1048576) (585703/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1139/2048) (2535/1048576) (by norm_num) hx4
  have hc4r : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4252844713/5000000000) := cos_encl2 _ (1139/2048) (isub (13250217/15625000) (4252844713/5000000000) (imul_nn (8492901743/10000000000) (8492926563/10000000000) pt95.1 hd4.1 (by norm_num)) (imul_px (-12762863/10000000000) (12762863/10000000000) pt95.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5299755473/10000000000) := sin_encl2 _ (1139/2048) (iadd (105173513/200000000) (5299755473/10000000000) (imul_nn (5279207847/10000000000) (1319805819/2500000000) pt95.2 hd4.1 (by norm_num)) (imul_px (-20532197/10000000000) (20532197/10000000000) pt95.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (13250217/15625000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4252844713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (105173513/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (5299755473/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (194407979/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1960526539/5000000000) := imul_nn (194407979/500000000) (1960526539/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2411112647/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (488628763/2000000000) := imul_nn (2411112647/10000000000) (488628763/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2230918899/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2315097247/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2269245851/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1175419401/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (853473/2097152) := rpow_mid 5 (by norm_num) rp249 rp250 h1 h2
  have hx5r : (184539760477499361387/8192000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1126606538704493/50000000000000) := imul_nn (184539760477499361387/8192000000000000000) (1126606538704493/50000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (481925/131072) (482683/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (471/128) (379/131072) (by norm_num) hx5
  have hc5r : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6857609/8000000) := cos_encl2 _ (471/128) (isub (-8601685497/10000000000) (-6857609/8000000) (imul_py (-8586866323/10000000000) (-1073353803/1250000000) pt96.1 hd5.1 (by norm_num)) (imul_nx (-7409587/5000000000) (7409587/5000000000) pt96.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-510015923/1000000000) := sin_encl2 _ (471/128) (iadd (-5149839201/10000000000) (-510015923/1000000000) (imul_py (-5125009929/10000000000) (-2562494251/5000000000) pt96.2 hd5.1 (by norm_num)) (imul_nx (-3103659/1250000000) (3103659/1250000000) pt96.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-8601685497/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-6857609/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-5149839201/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-510015923/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3500607647/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-693333071/2000000000) := imul_px (-3500607647/10000000000) (-693333071/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1047908953/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-257823759/1250000000) := imul_px (-1047908953/5000000000) (-257823759/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-317422187/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-287892027/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (34685589/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (28824873/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6166655/16777216) := rpow_mid 6 (by norm_num) rp251 rp252 h1 h2
  have hx6r : (205444932501050920981/8192000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2508463256920523/100000000000000) := imul_nn (205444932501050920981/8192000000000000000) (2508463256920523/100000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1632839/262144) (1634489/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12763/2048) (825/262144) (by norm_num) hx6
  have hc6r : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4994240717/5000000000) := cos_encl2 _ (12763/2048) (isub (2496301869/2500000000) (4994240717/5000000000) (imul_nn (4993409863/5000000000) (156044831/156250000) pt97.1 hd6.1 (by norm_num)) (imul_nx (-6449/40000000) (6449/40000000) pt97.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-480860323/10000000000) := sin_encl2 _ (12763/2048) (iadd (-543722719/10000000000) (-480860323/10000000000) (imul_py (-51229279/1000000000) (-128072563/2500000000) pt97.2 hd6.1 (by norm_num)) (imul_px (-31429929/10000000000) (31429929/10000000000) pt97.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2496301869/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4994240717/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543722719/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-480860323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (911143659/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3671379029/10000000000) := imul_nn (911143659/2500000000) (3671379029/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-199851419/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-175512761/10000000000) := imul_px (-199851419/10000000000) (-175512761/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4638449/19531250) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2519810921/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-13211737/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (112735969/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2828939/8388608) := rpow_mid 7 (by norm_num) rp253 rp254 h1 h2
  have hx7r : (223120003600724150519/8192000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3405342760848357/125000000000000) := imul_nn (223120003600724150519/8192000000000000000) (3405342760848357/125000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (275721/131072) (276599/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (4315/2048) (439/131072) (by norm_num) hx7
  have hc7r : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2539684209/5000000000) := cos_encl2 _ (4315/2048) (isub (-5136984221/10000000000) (-2539684209/5000000000) (imul_py (-2554095323/5000000000) (-5108161993/10000000000) pt98.1 hd7.1 (by norm_num)) (imul_px (-1151743/400000000) (1151743/400000000) pt98.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8613991363/10000000000) := sin_encl2 _ (4315/2048) (iadd (2144931343/2500000000) (8613991363/10000000000) (imul_nn (8596834257/10000000000) (4298441239/5000000000) pt98.2 hd7.1 (by norm_num)) (imul_nx (-3421777/2000000000) (3421777/2000000000) pt98.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-5136984221/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2539684209/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2144931343/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8613991363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1732375027/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1699972513/10000000000) := imul_px (-1732375027/10000000000) (-1699972513/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2871478519/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2904946341/10000000000) := imul_nn (2871478519/10000000000) (2904946341/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (642510861/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (102479801/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (569011009/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (301768231/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2625607/8388608) := rpow_mid 8 (by norm_num) rp255 rp256 h1 h2
  have hx8r : (238430846610444467561/8192000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14556090791765089/500000000000000) := imul_nn (238430846610444467561/8192000000000000000) (14556090791765089/500000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1041389/262144) (1043219/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (8143/2048) (915/262144) (by norm_num) hx8
  have hc8r : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6689715733/10000000000) := cos_encl2 _ (8143/2048) (isub (-1348296297/2000000000) (-6689715733/10000000000) (imul_py (-839452383/1250000000) (-3357789077/5000000000) pt99.1 hd8.1 (by norm_num)) (imul_nx (-25862421/10000000000) (25862421/10000000000) pt99.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3692999423/5000000000) := sin_encl2 _ (8143/2048) (iadd (-7432925023/10000000000) (-3692999423/5000000000) (imul_py (-7409484503/10000000000) (-3704719683/5000000000) pt99.2 hd8.1 (by norm_num)) (imul_nx (-586013/250000000) (586013/250000000) pt99.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1348296297/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6689715733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7432925023/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3692999423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2110061763/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2076918063/10000000000) := imul_px (-2110061763/10000000000) (-2076918063/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2326481339/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-286636141/1250000000) := imul_px (-2326481339/10000000000) (-286636141/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-733775451/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-251415931/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (259286853/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (362296591/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2458421/8388608) := rpow_mid 9 (by norm_num) rp257 rp258 h1 h2
  have hx9r : (62983991815460249681/2048000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15380572041359777/500000000000000) := imul_nn (62983991815460249681/2048000000000000000) (15380572041359777/500000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5894211/1048576) (5902269/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (45/8) (4029/1048576) (by norm_num) hx9
  have hc9r : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3967269243/5000000000) := cos_encl2 _ (45/8) (isub (1971868523/2500000000) (3967269243/5000000000) (imul_nn (7910977089/10000000000) (7911035489/10000000000) pt100.1 hd9.1 (by norm_num)) (imul_nx (-23502997/10000000000) (23502997/10000000000) pt100.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6086380347/10000000000) := sin_encl2 _ (45/8) (iadd (-3073609749/5000000000) (-6086380347/10000000000) (imul_py (-2446729/4000000) (-1223355469/2000000000) pt100.2 hd9.1 (by norm_num)) (imul_px (-15198499/5000000000) (15198499/5000000000) pt100.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1971868523/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3967269243/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3073609749/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-6086380347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2291797691/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1162674191/5000000000) := imul_nn (2291797691/10000000000) (1162674191/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-900772423/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-884234437/5000000000) := imul_px (-900772423/5000000000) (-884234437/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (824246789/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1068268727/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-64148557/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-260968923/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2317909/8388608) := rpow_mid 10 (by norm_num) rp259 rp260 h1 h2
  have hx10r : (26401670934768298571/819200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8059047825482283/250000000000000) := imul_nn (26401670934768298571/819200000000000000) (8059047825482283/250000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (852011/1048576) (860117/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (209/256) (4053/1048576) (by norm_num) hx10
  have hc10r : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (55012873/80000000) := cos_encl2 _ (209/256) (isub (6820226747/10000000000) (55012873/80000000) (imul_nn (1712098089/2500000000) (1712110879/2500000000) pt101.1 hd10.1 (by norm_num)) (imul_px (-28165609/10000000000) (28165609/10000000000) pt101.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (228542647/312500000) := sin_encl2 _ (209/256) (iadd (1452073697/2000000000) (228542647/312500000) (imul_nn (7286839377/10000000000) (1821723453/2500000000) pt101.2 hd10.1 (by norm_num)) (imul_px (-6617723/2500000000) (6617723/2500000000) pt101.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (6820226747/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (55012873/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1452073697/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (228542647/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1867663157/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (118757443/625000000) := imul_nn (1867663157/10000000000) (118757443/625000000) hp10 hc10 (by norm_num)
  have hi10 : (994096181/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (2020801767/10000000000) := imul_nn (994096181/5000000000) (2020801767/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1345954973/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (593677563/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (352610611/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (39077043/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (549433/2097152) := rpow_mid 11 (by norm_num) rp261 rp262 h1 h2
  have hx11r : (137472534937113289937/4096000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16785266909594841/500000000000000) := imul_nn (137472534937113289937/4096000000000000000) (16785266909594841/500000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1125489/524288) (1129871/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (4405/2048) (2191/524288) (by norm_num) hx11
  have hc11r : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1089185669/2000000000) := cos_encl2 _ (4405/2048) (isub (-2757941993/5000000000) (-1089185669/2000000000) (imul_py (-342558131/625000000) (-1096176447/2000000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-3495389/1000000000) (3495389/1000000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1048384841/1250000000) := sin_encl2 _ (4405/2048) (iadd (4170598033/5000000000) (1048384841/1250000000) (imul_nn (4182050439/5000000000) (2091043479/2500000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-5726203/2500000000) (5726203/2500000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2757941993/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1089185669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4170598033/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1048384841/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-722553417/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-353368909/2500000000) := imul_px (-722553417/5000000000) (-353368909/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2164934363/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1098665673/5000000000) := imul_nn (2164934363/10000000000) (1098665673/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (155850389/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1554912179/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (574031117/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3174257421/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4186935/16777216) := rpow_mid 12 (by norm_num) rp263 rp264 h1 h2
  have hx12r : (284921881371234430643/8192000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17394346548522251/500000000000000) := imul_nn (284921881371234430643/8192000000000000000) (17394346548522251/500000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3527967/1048576) (3536609/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6899/2048) (4321/1048576) (by norm_num) hx12
  have hc12r : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4866982913/5000000000) := cos_encl2 _ (6899/2048) (isub (-4876300821/5000000000) (-4866982913/5000000000) (imul_py (-4871662549/5000000000) (-974324237/1000000000) pt103.1 hd12.1 (by norm_num)) (imul_nx (-72473/78125000) (72473/78125000) pt103.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2210966943/10000000000) := sin_encl2 _ (6899/2048) (iadd (-17900681/78125000) (-2210966943/10000000000) (imul_py (-2251136613/10000000000) (-1125558749/5000000000) pt103.2 hd12.1 (by norm_num)) (imul_nx (-8030111/2000000000) (8030111/2000000000) pt103.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4876300821/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4866982913/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-17900681/78125000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2210966943/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2433866809/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2405747951/10000000000) := imul_px (-2433866809/10000000000) (-2405747951/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-285907699/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-546440093/10000000000) := imul_px (-285907699/5000000000) (-546440093/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1187063697/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-212708943/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2298340187/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (164238583/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4003855/16777216) := rpow_mid 13 (by norm_num) rp265 rp266 h1 h2
  have hx13r : (294099658275789741939/8192000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1795464550223701/50000000000000) := imul_nn (294099658275789741939/8192000000000000000) (1795464550223701/50000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2351383/524288) (2355945/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4597/1024) (2281/524288) (by norm_num) hx13
  have hc13r : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1085196731/5000000000) := cos_encl2 _ (4597/1024) (isub (-281908817/1250000000) (-1085196731/5000000000) (imul_py (-2212842471/10000000000) (-2212821527/10000000000) pt104.1 hd13.1 (by norm_num)) (imul_nx (-8485613/2000000000) (8485613/2000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871186951/5000000000) := sin_encl2 _ (4597/1024) (iadd (-9761720861/10000000000) (-4871186951/5000000000) (imul_py (-975209353/1000000000) (-9752001233/10000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-9627331/10000000000) (9627331/10000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-281908817/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1085196731/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-9761720861/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4871186951/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-134554151/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-512796557/10000000000) := imul_px (-134554151/2500000000) (-512796557/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1164809313/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2301820331/10000000000) := imul_px (-1164809313/5000000000) (-2301820331/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1725280301/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1363632329/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-31278439/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (325996997/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3841495/16777216) := rpow_mid 14 (by norm_num) rp267 rp268 h1 h2
  have hx14r : (3782461905886344319/102400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2309175163414133/62500000000000) := imul_nn (3782461905886344319/102400000000000000) (2309175163414133/62500000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5790081/1048576) (5799551/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5659/1024) (4735/1048576) (by norm_num) hx14
  have hc14r : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3650624499/5000000000) := cos_encl2 _ (5659/1024) (isub (452447809/625000000) (3650624499/5000000000) (imul_nn (1817542477/2500000000) (3635122017/5000000000) pt105.1 hd14.1 (by norm_num)) (imul_nx (-7751241/2500000000) (7751241/2500000000) pt105.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3416608167/5000000000) := sin_encl2 _ (5659/1024) (iadd (-1379789213/2000000000) (-3416608167/5000000000) (imul_py (-3433058101/5000000000) (-6866046197/10000000000) pt105.2 hd14.1 (by norm_num)) (imul_px (-32829863/10000000000) (32829863/10000000000) pt105.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (452447809/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3650624499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1379789213/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3416608167/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1640556521/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (835886941/5000000000) := imul_nn (1640556521/10000000000) (835886941/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-7898291/50000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-193569937/1250000000) := imul_px (-7898291/50000000) (-193569937/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-4236189/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (308141553/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1610936639/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-1222562499/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (462033/2097152) := rpow_mid 15 (by norm_num) rp269 rp270 h1 h2
  have hx15r : (310507744108472834131/8192000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74048247686413/1953125000000) := imul_nn (310507744108472834131/8192000000000000000) (74048247686413/1953125000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (214297/1048576) (223975/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (107/512) (4839/1048576) (by norm_num) hx15
  have hc15r : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (19583991/20000000) := cos_encl2 _ (107/512) (isub (61079643/62500000) (19583991/20000000) (imul_nn (4891158553/5000000000) (4891210637/5000000000) pt106.1 hd15.1 (by norm_num)) (imul_px (-4787113/5000000000) (4787113/5000000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2119809011/10000000000) := sin_encl2 _ (107/512) (iadd (1014749247/5000000000) (2119809011/10000000000) (imul_nn (1037321353/5000000000) (2074664799/10000000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-11286053/2500000000) (11286053/2500000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (61079643/62500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (19583991/20000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (1014749247/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (2119809011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1065209143/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (107865931/500000000) := imul_nn (1065209143/5000000000) (107865931/500000000) hp15 hc15 (by norm_num)
  have hi15 : (88484487/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (467024669/10000000000) := imul_nn (88484487/2000000000) (467024669/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1022847253/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2465460173/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-292128551/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-75553783/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (445673/2097152) := rpow_mid 16 (by norm_num) rp271 rp272 h1 h2
  have hx16r : (158953897740313931281/4096000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4852030263921183/125000000000000) := imul_nn (158953897740313931281/4096000000000000000) (4852030263921183/125000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (1161809/1048576) (1171887/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (2279/2048) (5039/1048576) (by norm_num) hx16
  have hc16r : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4464684169/10000000000) := cos_encl2 _ (2279/2048) (isub (4378427321/10000000000) (4464684169/10000000000) (imul_nn (4421530217/10000000000) (4421581273/10000000000) pt107.1 hd16.1 (by norm_num)) (imul_px (-2693931/625000000) (2693931/625000000) pt107.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8990619359/10000000000) := sin_encl2 _ (2279/2048) (iadd (8948019399/10000000000) (8990619359/10000000000) (imul_nn (1793853519/2000000000) (8969371163/10000000000) pt107.2 hd16.1 (by norm_num)) (imul_px (-5312049/2500000000) (5312049/2500000000) pt107.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4378427321/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4464684169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (8948019399/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (8990619359/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (460225193/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (474402711/5000000000) := imul_nn (460225193/5000000000) (474402711/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (940544093/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1910627509/10000000000) := imul_nn (940544093/5000000000) (1910627509/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (741536223/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (682853119/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (356286991/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1155089679/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3446665/16777216) := rpow_mid 17 (by norm_num) rp273 rp274 h1 h2
  have hx17r : (81214768810680500359/2048000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (19832493408399777/500000000000000) := imul_nn (81214768810680500359/2048000000000000000) (19832493408399777/500000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (2051573/1048576) (2061835/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (4017/2048) (5131/1048576) (by norm_num) hx17
  have hc17r : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470301601/1250000000) := cos_encl2 _ (4017/2048) (isub (-1926476081/5000000000) (-470301601/1250000000) (imul_py (-3807705279/10000000000) (-3807659691/10000000000) pt108.1 hd17.1 (by norm_num)) (imul_px (-45246883/10000000000) (45246883/10000000000) pt108.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (926532791/1000000000) := sin_encl2 _ (4017/2048) (iadd (9227952693/10000000000) (926532791/1000000000) (imul_nn (9246584949/10000000000) (4623347827/5000000000) pt108.2 hd17.1 (by norm_num)) (imul_nx (-291129/156250000) (291129/156250000) pt108.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-1926476081/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-470301601/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9227952693/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (926532791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-79153987/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-764431617/10000000000) := imul_px (-79153987/1000000000) (-764431617/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (374979523/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (951721711/5000000000) := imul_nn (374979523/2000000000) (951721711/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1087302511/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1324916989/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2587471597/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3058533101/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1669179/8388608) := rpow_mid 18 (by norm_num) rp275 rp276 h1 h2
  have hx18r : (41426614516503034883/1024000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1011630115263971/25000000000000) := imul_nn (41426614516503034883/1024000000000000000) (1011630115263971/25000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2890253/1048576) (2900467/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5655/2048) (5107/1048576) (by norm_num) hx18
  have hc18r : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9267110453/10000000000) := cos_encl2 _ (5655/2048) (isub (-372135363/400000000) (-9267110453/10000000000) (imul_py (-9285302329/10000000000) (-9285192199/10000000000) pt109.1 hd18.1 (by norm_num)) (imul_px (-9040873/5000000000) (9040873/5000000000) pt109.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (469723901/1250000000) := sin_encl2 _ (5655/2048) (iadd (1833650313/5000000000) (469723901/1250000000) (imul_nn (37125239/100000000) (1856283967/5000000000) pt109.2 hd18.1 (by norm_num)) (imul_nx (-22611637/5000000000) (22611637/5000000000) pt109.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-372135363/400000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-9267110453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1833650313/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (469723901/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1851202647/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-91163977/500000000) := imul_px (-1851202647/10000000000) (-91163977/500000000) hp18 hc18 (by norm_num)
  have hi18 : (360765863/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (186932867/2500000000) := imul_nn (360765863/5000000000) (186932867/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (2587219/80000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (413277219/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3309003323/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (3806264569/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3239041/16777216) := rpow_mid 19 (by norm_num) rp277 rp278 h1 h2
  have hx19r : (337612317790095280839/8192000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2576384106771419/62500000000000) := imul_nn (337612317790095280839/8192000000000000000) (2576384106771419/62500000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3683743/1048576) (3694177/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (7205/2048) (5217/1048576) (by norm_num) hx19
  have hc19r : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4640630813/5000000000) := cos_encl2 _ (7205/2048) (isub (-9317959601/10000000000) (-4640630813/5000000000) (imul_py (-1859933633/2000000000) (-4649776531/5000000000) pt110.1 hd19.1 (by norm_num)) (imul_nx (-4572859/2500000000) (4572859/2500000000) pt110.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3630120371/10000000000) := sin_encl2 _ (7205/2048) (iadd (-744540701/2000000000) (-3630120371/10000000000) (imul_py (-367643469/1000000000) (-1838194593/5000000000) pt110.2 hd19.1 (by norm_num)) (imul_nx (-9253763/2000000000) (9253763/2000000000) pt110.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9317959601/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4640630813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-744540701/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-3630120371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-14391543/80000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1771363813/10000000000) := imul_px (-14391543/80000000) (-1771363813/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-89839021/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-346411087/5000000000) := imul_px (-89839021/1250000000) (-346411087/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-2951081/20000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-302339/3200000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (518058231/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (622688479/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3147553/16777216) := rpow_mid 20 (by norm_num) rp279 rp280 h1 h2
  have hx20r : (343493658217866151389/8192000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (20970125914884209/500000000000000) := imul_nn (343493658217866151389/8192000000000000000) (20970125914884209/500000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4436799/1048576) (4447425/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (2169/512) (5313/1048576) (by norm_num) hx20
  have hc20r : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-907544493/2000000000) := cos_encl2 _ (2169/512) (isub (-28924067/62500000) (-907544493/2000000000) (imul_py (-4582816007/10000000000) (-2291378589/5000000000) pt111.1 hd20.1 (by norm_num)) (imul_nx (-45034713/10000000000) (45034713/10000000000) pt111.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8864735879/10000000000) := sin_encl2 _ (2169/512) (iadd (-1782258211/2000000000) (-8864735879/10000000000) (imul_py (-4444035257/5000000000) (-444397821/500000000) pt111.2 hd20.1 (by norm_num)) (imul_nx (-23220541/10000000000) (23220541/10000000000) pt111.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-28924067/62500000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-907544493/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1782258211/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8864735879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-868225421/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-84141117/1000000000) := imul_px (-868225421/10000000000) (-84141117/1000000000) hp20 hc20 (by norm_num)
  have hi20 : (-167183643/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1643751429/10000000000) := imul_px (-167183643/1000000000) (-1643751429/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2343765921/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-357244109/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (36738189/400000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (734845483/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (191433/1048576) := rpow_mid 21 (by norm_num) rp281 rp282 h1 h2
  have hx21r : (349087987231697393941/8192000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (133197856650439/3125000000000) := imul_nn (349087987231697393941/8192000000000000000) (133197856650439/3125000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (5152367/1048576) (5163409/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (5037/1024) (5521/1048576) (by norm_num) hx21
  have hc21r : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (131402481/625000000) := cos_encl2 _ (5037/1024) (isub (499836253/2500000000) (131402481/625000000) (imul_nn (2050878139/10000000000) (2050906569/10000000000) pt112.1 hd21.1 (by norm_num)) (imul_nx (-51533127/10000000000) (51533127/10000000000) pt112.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9776495633/10000000000) := sin_encl2 _ (5037/1024) (iadd (-2449557079/2500000000) (-9776495633/10000000000) (imul_py (-9787429809/10000000000) (-489364707/500000000) pt112.2 hd21.1 (by norm_num)) (imul_px (-10798507/10000000000) (10798507/10000000000) pt112.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (499836253/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (131402481/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-2449557079/2500000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9776495633/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (180347071/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (383831347/10000000000) := imul_nn (180347071/5000000000) (383831347/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1788810961/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-27558437/156250000) := imul_px (-1788810961/10000000000) (-27558437/156250000) hp21 hs21 (by norm_num)
  have hS21 : (-1983071779/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-701194599/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-217589059/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (-147024501/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1474269/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2984361/16777216) := rpow_mid 22 (by norm_num) rp283 rp284 h1 h2
  have hx22r : (354422018744409745553/8192000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21637297173514491/500000000000000) := imul_nn (354422018744409745553/8192000000000000000) (21637297173514491/500000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (2917733/524288) (2923163/524288) hx22r (by norm_num)
  have hd22 := dtrig _ (713/128) (2715/524288) (by norm_num) hx22
  have hc22r : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7598729141/10000000000) := cos_encl2 _ (713/128) (isub (1882723139/2500000000) (7598729141/10000000000) (imul_nn (1891190033/2500000000) (1512972313/2000000000) pt113.1 hd22.1 (by norm_num)) (imul_nx (-4233447/1250000000) (4233447/1250000000) pt113.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1300167019/2000000000) := sin_encl2 _ (713/128) (iadd (-6579271327/10000000000) (-1300167019/2000000000) (imul_py (-6540097057/10000000000) (-1308001873/2000000000) pt113.2 hd22.1 (by norm_num)) (imul_px (-3917427/1000000000) (3917427/1000000000) pt113.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1882723139/2500000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (7598729141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-6579271327/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1300167019/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (1323528461/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (270335089/2000000000) := imul_nn (1323528461/10000000000) (270335089/2000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1170332477/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-228499881/2000000000) := imul_px (-1170332477/10000000000) (-228499881/2000000000) hp22 hs22 (by norm_num)
  have hS22 : (-329771659/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-50713753/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-2040688713/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-1436548407/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2875727/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1455585/8388608) := rpow_mid 23 (by norm_num) rp285 rp286 h1 h2
  have hx23r : (179759451146272014083/4096000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (21948459511510329/500000000000000) := imul_nn (179759451146272014083/4096000000000000000) (21948459511510329/500000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6488031/1048576) (6499361/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12683/2048) (5665/1048576) (by norm_num) hx23
  have hc23r : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9964117083/10000000000) := cos_encl2 _ (12683/2048) (isub (995422643/1000000000) (9964117083/10000000000) (imul_nn (2489774771/2500000000) (9959244429/10000000000) pt114.1 hd23.1 (by norm_num)) (imul_nx (-2436327/5000000000) (2436327/5000000000) pt114.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169619247/2000000000) := sin_encl2 _ (12683/2048) (iadd (-955720331/10000000000) (-169619247/2000000000) (imul_py (-180382973/2000000000) (-901901701/10000000000) pt114.2 hd23.1 (by norm_num)) (imul_px (-26902733/5000000000) (26902733/5000000000) pt114.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (995422643/1000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9964117083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-955720331/10000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-169619247/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1706220967/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1728966161/10000000000) := imul_nn (1706220967/10000000000) (1728966161/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-165835879/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-29073873/2000000000) := imul_px (-165835879/10000000000) (-29073873/2000000000) hp23 hs23 (by norm_num)
  have hS23 : (1046677649/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (209781551/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-137907787/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-395479443/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (701925/4194304) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1421389/8388608) := rpow_mid 24 (by norm_num) rp287 rp288 h1 h2
  have hx24r : (364398830241417481661/8192000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (22246376812441901/500000000000000) := imul_nn (364398830241417481661/8192000000000000000) (22246376812441901/500000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (524263/1048576) (535577/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (1035/2048) (5657/1048576) (by norm_num) hx24
  have hc24r : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8776067383/10000000000) := cos_encl2 _ (1035/2048) (isub (4361851403/5000000000) (8776067383/10000000000) (imul_nn (4374910713/5000000000) (8749948763/10000000000) pt115.1 hd24.1 (by norm_num)) (imul_px (-1305931/500000000) (1305931/500000000) pt115.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4888527199/10000000000) := sin_encl2 _ (1035/2048) (iadd (4794045921/10000000000) (4888527199/10000000000) (imul_nn (1210312833/2500000000) (1210330447/2500000000) pt115.2 hd24.1 (by norm_num)) (imul_px (-47205411/10000000000) (47205411/10000000000) pt115.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4361851403/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (8776067383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (4794045921/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (4888527199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (364982193/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1487041193/10000000000) := imul_nn (364982193/2500000000) (1487041193/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (401146493/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (207081401/2500000000) := imul_nn (401146493/5000000000) (207081401/2500000000) hp24 hs24 (by norm_num)
  have hS24 : (2506606421/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3165293601/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-702115803/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-94199021/1250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (2743963/16777216) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (43417/262144) := rpow_mid 25 (by norm_num) rp289 rp290 h1 h2
  have hx25r : (46134940119388055027/1024000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (22532130774083693/500000000000000) := imul_nn (46134940119388055027/1024000000000000000) (22532130774083693/500000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (280847/262144) (283633/262144) hx25r (by norm_num)
  have hd25 := dtrig _ (2205/2048) (1393/262144) (by norm_num) hx25
  have hc25r : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1197373881/2500000000) := cos_encl2 _ (2205/2048) (isub (234793207/500000000) (1197373881/2500000000) (imul_nn (4742646351/10000000000) (4742713313/10000000000) pt116.1 hd25.1 (by norm_num)) (imul_px (-46782211/10000000000) (46782211/10000000000) pt116.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (8828989457/10000000000) := sin_encl2 _ (2205/2048) (iadd (4389230401/5000000000) (8828989457/10000000000) (imul_nn (440183149/500000000) (8803787279/10000000000) pt116.2 hd25.1 (by norm_num)) (imul_px (-12601089/5000000000) (12601089/5000000000) pt116.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (234793207/500000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (1197373881/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (4389230401/5000000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (8828989457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (153604477/2000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (396624617/5000000000) := imul_nn (153604477/2000000000) (396624617/5000000000) hp25 hc25 (by norm_num)
  have hi25 : (1435743071/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1462281171/10000000000) := imul_nn (1435743071/10000000000) (1462281171/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1637314403/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (791708567/2000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (6302293/2000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (708689003/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2684089/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (2718473/16777216) := rpow_mid 26 (by norm_num) rp291 rp292 h1 h2
  have hx26r : (373576607145972792957/8192000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (22806675766156667/500000000000000) := imul_nn (373576607145972792957/8192000000000000000) (22806675766156667/500000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1698601/1048576) (1710295/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (3329/2048) (5847/1048576) (by norm_num) hx26
  have hc26r : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-98192093/2000000000) := cos_encl2 _ (3329/2048) (isub (-602324889/10000000000) (-98192093/2000000000) (imul_py (-546646927/10000000000) (-546638427/10000000000) pt117.1 hd26.1 (by norm_num)) (imul_px (-27838981/5000000000) (27838981/5000000000) pt117.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (624255991/625000000) := sin_encl2 _ (3329/2048) (iadd (9981844267/10000000000) (624255991/625000000) (imul_nn (2496223111/2500000000) (9985047679/10000000000) pt117.2 hd26.1 (by norm_num)) (imul_nx (-3048177/10000000000) (3048177/10000000000) pt117.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (-602324889/10000000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (-98192093/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9981844267/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (624255991/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (-97596881/10000000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (-78545903/10000000000) := imul_px (-97596881/10000000000) (-78545903/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (399234271/2500000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (202300913/1250000000) := imul_nn (399234271/2500000000) (202300913/1250000000) hp26 hs26 (by norm_num)
  have hS26 : (127081277/400000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (969999233/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (1628448549/10000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2327096307/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (1313855/8388608) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2661763/16777216) := rpow_mid 27 (by norm_num) rp293 rp294 h1 h2
  have hx27r : (47237993861601751603/1024000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (23070858062036603/500000000000000) := imul_nn (47237993861601751603/1024000000000000000) (23070858062036603/500000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2252539/1048576) (2264325/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (4411/2048) (5893/1048576) (by norm_num) hx27
  have hc27r : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2729203887/5000000000) := cos_encl2 _ (4411/2048) (isub (-694040899/1250000000) (-2729203887/5000000000) (imul_py (-1101082191/2000000000) (-5505324011/10000000000) pt118.1 hd27.1 (by norm_num)) (imul_px (-46916237/10000000000) (46916237/10000000000) pt118.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (32730551/39062500) := sin_encl2 _ (4411/2048) (iadd (831700837/1000000000) (32730551/39062500) (imul_nn (1669589759/2000000000) (8348080631/10000000000) pt118.2 hd27.1 (by norm_num)) (imul_nx (-1237617/400000000) (1237617/400000000) pt118.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-694040899/1250000000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-2729203887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (831700837/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (32730551/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-880895799/10000000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-106864517/1250000000) := imul_px (-880895799/10000000000) (-106864517/1250000000) hp27 hc27 (by norm_num)
  have hi27 : (1302640799/10000000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1329360499/10000000000) := imul_nn (1302640799/10000000000) (1329360499/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (1148068063/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (756270199/2500000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (732772337/2500000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (1828228403/5000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (2574501/16777216) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (652059/4194304) := rpow_mid 28 (by norm_num) rp303 rp304 h1 h2
  have hx28r : (191036950670545298269/4096000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (2915678946404091/62500000000000) := imul_nn (191036950670545298269/4096000000000000000) (2915678946404091/62500000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (2786673/1048576) (2798223/1048576) hx28r (by norm_num)
  have hd28 := dtrig _ (2727/1024) (5775/1048576) (by norm_num) hx28
  have hc28r : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8851341011/10000000000) := cos_encl2 _ (2727/1024) (isub (-445109719/500000000) (-8851341011/10000000000) (imul_py (-887683501/1000000000) (-8876700381/10000000000) pt119.1 hd28.1 (by norm_num)) (imul_px (-2535937/1000000000) (2535937/1000000000) pt119.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1163357539/2500000000) := sin_encl2 _ (2727/1024) (iadd (455558253/1000000000) (1163357539/2500000000) (imul_nn (2302235713/5000000000) (230227063/500000000) pt119.2 hd28.1 (by norm_num)) (imul_nx (-763889/156250000) (763889/156250000) pt119.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-445109719/500000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-8851341011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (455558253/1000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (1163357539/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-138396167/1000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-679128953/5000000000) := imul_px (-138396167/1000000000) (-679128953/5000000000) hp28 hc28 (by norm_num)
  have hi28 : (699064241/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (723436121/10000000000) := imul_nn (699064241/10000000000) (723436121/10000000000) hp28 hs28 (by norm_num)
  have hS28 : (114021807/1250000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (166682289/1000000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (3630153589/10000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4379892927/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (1262091/8388608) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (319701/2097152) := rpow_mid 29 (by norm_num) rp305 rp306 h1 h2
  have hx29r : (48262188395246328251/1024000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (188568566479293/4000000000000) := imul_nn (48262188395246328251/1024000000000000000) (188568566479293/4000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (3301693/1048576) (3313347/1048576) hx29r (by norm_num)
  have hd29 := dtrig _ (1615/512) (5827/1048576) (by norm_num) hx29
  have hc29r : (-2499974747/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2499583167/2500000000) := cos_encl2 _ (1615/512) (isub (-2499974747/2500000000) (-2499583167/2500000000) (imul_py (-399967721/400000000) (-9999038631/10000000000) pt120.1 hd29.1 (by norm_num)) (imul_nx (-705963/10000000000) (705963/10000000000) pt120.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (-45651229/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14294143/2000000000) := sin_encl2 _ (1615/512) (iadd (-45651229/2500000000) (-14294143/2000000000) (imul_py (-127038797/10000000000) (-63518417/5000000000) pt120.2 hd29.1 (by norm_num)) (imul_nx (-55566119/10000000000) (55566119/10000000000) pt120.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-2499974747/2500000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2499583167/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (-45651229/2500000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (-14294143/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-304887553/2000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1504278859/10000000000) := imul_px (-304887553/2000000000) (-1504278859/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (-5567453/2000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (-10752981/10000000000) := imul_px (-5567453/2000000000) (-10752981/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-612263309/10000000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (162544031/10000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (900579081/2500000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2184569973/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (1238251/8388608) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (1254815/8388608) := rpow_mid 30 (by norm_num) rp307 rp308 h1 h2
  have hx30r : (389984692978655885149/8192000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (23808381671641399/500000000000000) := imul_nn (389984692978655885149/8192000000000000000) (23808381671641399/500000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (1899627/524288) (1905557/524288) hx30r (by norm_num)
  have hd30 := dtrig _ (929/256) (2965/524288) (by norm_num) hx30
  have hc30r : (-4431210377/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2202329309/2500000000) := cos_encl2 _ (929/256) (isub (-4431210377/5000000000) (-2202329309/2500000000) (imul_py (-2208984911/2500000000) (-4417899173/5000000000) pt121.1 hd30.1 (by norm_num)) (imul_nx (-2648111/1000000000) (2648111/1000000000) pt121.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-4732508697/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1158123559/2500000000) := sin_encl2 _ (929/256) (iadd (-4732508697/10000000000) (-1158123559/2500000000) (imul_py (-4682538907/10000000000) (-2341232013/5000000000) pt121.2 hd30.1 (by norm_num)) (imul_nx (-4996979/1000000000) (4996979/1000000000) pt121.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-4431210377/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-2202329309/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-4732508697/10000000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1158123559/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-165711321/1250000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-4063601/31250000) := imul_px (-165711321/1250000000) (-4063601/31250000) hp30 hc30 (by norm_num)
  have hi30 : (-88489397/1250000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-85475901/1250000000) := imul_px (-88489397/1250000000) (-85475901/1250000000) hp30 hs30 (by norm_num)
  have hS30 : (-1937953877/10000000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (-1137808289/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (723600287/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (1842666369/5000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (607811/4194304) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2464081/16777216) := rpow_mid 31 (by norm_num) rp309 rp310 h1 h2
  have hx31r : (393744406853362741539/8192000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (751184700981323/15625000000000) := imul_nn (393744406853362741539/8192000000000000000) (751184700981323/15625000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (4280497/1048576) (4292431/1048576) hx31r (by norm_num)
  have hd31 := dtrig _ (2093/512) (5967/1048576) (by norm_num) hx31
  have hc31r : (-5893069/10000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5800644011/10000000000) := cos_encl2 _ (2093/512) (isub (-5893069/10000000) (-5800644011/10000000000) (imul_py (-5846903841/10000000000) (-584680917/1000000000) pt122.1 hd31.1 (by norm_num)) (imul_nx (-46165159/10000000000) (46165159/10000000000) pt122.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-8145837527/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4039580843/5000000000) := sin_encl2 _ (2093/512) (iadd (-8145837527/10000000000) (-4039580843/5000000000) (imul_py (-2028141321/2500000000) (-8112433929/10000000000) pt122.2 hd31.1 (by norm_num)) (imul_nx (-33272243/10000000000) (33272243/10000000000) pt122.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-5893069/10000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-5800644011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-8145837527/10000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-4039580843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-865519009/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-52536953/625000000) := imul_px (-865519009/10000000000) (-52536953/625000000) hp31 hc31 (by norm_num)
  have hi31 : (-598192319/5000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-1170779071/10000000000) := imul_px (-598192319/5000000000) (-1170779071/10000000000) hp31 hs31 (by norm_num)
  have hS31 : (-1401736443/5000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-1978399537/10000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (169801651/1000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (2514553667/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have e1 := imul_nx (865549797/10000000000) (618735227/5000000000) hM hS31 (by norm_num)
  have e2 := imul_nn (475332693/200000000) (17601875669/5000000000) hT hI31 (by norm_num)
  have e3 := icmul (-26831089279/10000000000) (-1628645543/625000000) (((31:ℕ)):ℝ) (by positivity) hr31 (by norm_num)
  have hPR : (-2147368/9765625) ≤ PRe 31 σ t ∧ PRe 31 σ t ≤ (648930819/625000000) := iadd (-2147368/9765625) (648930819/625000000) (iadd (24632184447/10000000000) (1138788181/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9812155101/2500000000) (-13845536457/5000000000) hT hS31 (by norm_num)
  have f2 := imul_py (-221987941/2000000000) (-742882223/10000000000) hM hI31 (by norm_num)
  have f3 := icmul (-18543961889/5000000000) (-36294151201/10000000000) (((31:ℕ)):ℝ) (by positivity) hi31 (by norm_num)
  have hPI : (-110579349/500000000) ≤ PIm 31 σ t ∧ PIm 31 σ t ≤ (10506790569/10000000000) := isub (-110579349/500000000) (10506790569/10000000000) (isub (-38505738181/10000000000) (-26581133209/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (143/256) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (15/128) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (367758671/10000000000) (382045501/10000000000) hM hr31 (by norm_num)
  have u2 := imul_px (-4187346233/2500000000) (-655481929/400000000) hT hi31 (by norm_num)
  have hY := iadd (-16381626261/10000000000) (-4001250681/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6058633063/5000000000) (-1470688371/1250000000) hT hr31 (by norm_num)
  have v2 := imul_nx (512215843/10000000000) (528091657/10000000000) hM hi31 (by norm_num)
  have hYI := isub (-12645357783/10000000000) (-12277722811/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2482910157/10000000000) (-305480957/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1962482910157/10000000000) (-980760552361/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16402387619/10000000000) (7/4) hT h2s (by norm_num)
  have g1 := imul_nx (164883747339/10000000000) (84928313179/5000000000) hw hr31 (by norm_num)
  have g2 := imul_px (-2093673117/10000000000) (-1920357213/10000000000) hwi hi31 (by norm_num)
  have hZ := iadd (81395037111/5000000000) (33587253829/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-757329133/5000000000) (-1378770347/10000000000) hwi hr31 (by norm_num)
  have g4 := imul_nx (229650785673/10000000000) (46957688121/2000000000) hw hi31 (by norm_num)
  have hZI := isub (-236303098871/10000000000) (-11551477801/500000000) g3 g4 (by norm_num)
  have hPR2 : (195037633/312500000) ≤ PRe2 31 σ t ∧ PRe2 31 σ t ≤ (19025147819/10000000000) := PRe2_encl 31 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20575319/62500000) ≤ PIm2 31 σ t ∧ PIm2 31 σ t ≤ (4052105567/2500000000) := PIm2_encl 31 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (195037633/312500000)^2 ≤ PRe2 31 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20575319/62500000)^2 ≤ PIm2 31 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 31 σ t (143/256) (9/16) (14) (2464081/16777216) (195037633/312500000) (20575319/62500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp31.2 hdR hdI (by norm_num)

end RB2_H_c70
end EM

#print axioms EM.RB2_H_c70.tile0
#print axioms EM.RB2_H_c70.tile1
#print axioms EM.RB2_H_c70.tile2
#print axioms EM.RB2_H_c70.tile3
#print axioms EM.RB2_H_c70.tile4
#print axioms EM.RB2_H_c70.tile5
#print axioms EM.RB2_H_c70.tile6
#print axioms EM.RB2_H_c70.tile7
#print axioms EM.RB2_H_c70.tile8
#print axioms EM.RB2_H_c70.tile9
