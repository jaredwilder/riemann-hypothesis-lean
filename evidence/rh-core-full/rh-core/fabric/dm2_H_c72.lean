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
namespace RB2_H_c72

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

theorem pt0 : ((-9783414687/10000000000) ≤ Real.cos (6861/2048) ∧ Real.cos (6861/2048) ≤ (-4891707343/5000000000)) ∧ ((-2069975139/10000000000) ≤ Real.sin (6861/2048) ∧ Real.sin (6861/2048) ≤ (-1034987569/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 76 128 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 75 128 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4524941269/5000000000) ≤ Real.cos (2767/1024) ∧ Real.cos (2767/1024) ≤ (-9049882537/10000000000)) ∧ ((531795691/1250000000) ≤ Real.sin (2767/1024) ∧ Real.sin (2767/1024) ≤ (4254365529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 76 128 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 75 128 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9143112751/10000000000) ≤ Real.cos (427/1024) ∧ Real.cos (427/1024) ≤ (571444547/625000000)) ∧ ((4050122123/10000000000) ≤ Real.sin (427/1024) ∧ Real.sin (427/1024) ≤ (1012530531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 76 128 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 75 128 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1859933633/2000000000) ≤ Real.cos (7205/2048) ∧ Real.cos (7205/2048) ≤ (-2324917041/2500000000)) ∧ ((-367643469/1000000000) ≤ Real.sin (7205/2048) ∧ Real.sin (7205/2048) ≤ (-3676434689/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 76 128 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 75 128 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((486725923/500000000) ≤ Real.cos (12395/2048) ∧ Real.cos (12395/2048) ≤ (9734518461/10000000000)) ∧ ((-457783807/2000000000) ≤ Real.sin (12395/2048) ∧ Real.sin (12395/2048) ≤ (-1144459517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 76 128 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 75 128 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-417255371/1250000000) ≤ Real.cos (1957/1024) ∧ Real.cos (1957/1024) ≤ (-3338042967/10000000000)) ∧ ((1885284797/2000000000) ≤ Real.sin (1957/1024) ∧ Real.sin (1957/1024) ≤ (4713211993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 76 128 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 75 128 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8106721147/10000000000) ≤ Real.cos (7715/2048) ∧ Real.cos (7715/2048) ≤ (-4053360573/5000000000)) ∧ ((-1171000807/2000000000) ≤ Real.sin (7715/2048) ∧ Real.sin (7715/2048) ≤ (-2927502017/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 76 128 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 75 128 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1275262823/2000000000) ≤ Real.cos (11067/2048) ∧ Real.cos (11067/2048) ≤ (1594078529/2500000000)) ∧ ((-1540683203/2000000000) ≤ Real.sin (11067/2048) ∧ Real.sin (11067/2048) ≤ (-3851708007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 76 128 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 75 128 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1667467311/2000000000) ≤ Real.cos (599/1024) ∧ Real.cos (599/1024) ≤ (2084334139/2500000000)) ∧ ((110433363/200000000) ≤ Real.sin (599/1024) ∧ Real.sin (599/1024) ≤ (5521668151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 76 128 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 75 128 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-3324231153/10000000000) ≤ Real.cos (3911/2048) ∧ Real.cos (3911/2048) ≤ (-207764447/625000000)) ∧ ((9431303581/10000000000) ≤ Real.sin (3911/2048) ∧ Real.sin (3911/2048) ≤ (4715651791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 76 128 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 75 128 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9997368827/10000000000) ≤ Real.cos (6387/2048) ∧ Real.cos (6387/2048) ≤ (-4998684413/5000000000)) ∧ ((114691489/5000000000) ≤ Real.sin (6387/2048) ∧ Real.sin (6387/2048) ≤ (229382979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 76 128 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 75 128 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-925231997/2000000000) ≤ Real.cos (4333/1024) ∧ Real.cos (4333/1024) ≤ (-289134999/625000000)) ∧ ((-4432793809/5000000000) ≤ Real.sin (4333/1024) ∧ Real.sin (4333/1024) ≤ (-8865587617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 76 128 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 75 128 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1304248047/2500000000) ≤ Real.cos (10775/2048) ∧ Real.cos (10775/2048) ≤ (5216992189/10000000000)) ∧ ((-8531294891/10000000000) ≤ Real.sin (10775/2048) ∧ Real.sin (10775/2048) ≤ (-853129489/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 76 128 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 75 128 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4990090077/5000000000) ≤ Real.cos (12739/2048) ∧ Real.cos (12739/2048) ≤ (1996036031/2000000000)) ∧ ((-314644279/5000000000) ≤ Real.sin (12739/2048) ∧ Real.sin (12739/2048) ≤ (-629288557/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 76 128 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 75 128 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1679825539/2500000000) ≤ Real.cos (427/512) ∧ Real.cos (427/512) ≤ (6719302157/10000000000)) ∧ ((3703072323/5000000000) ≤ Real.sin (427/512) ∧ Real.sin (427/512) ≤ (7406144647/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 76 128 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 75 128 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-526388777/5000000000) ≤ Real.cos (3433/2048) ∧ Real.cos (3433/2048) ≤ (-1052777553/10000000000)) ∧ ((9944428561/10000000000) ≤ Real.sin (3433/2048) ∧ Real.sin (3433/2048) ≤ (4972214281/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 76 128 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3189731/16777216) :=
  rpow_hi 17 (by norm_num) (75/128) 75 128 (3189731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4887111839/5000000000) ≤ Real.cos (3435/1024) ∧ Real.cos (3435/1024) ≤ (-9774223677/10000000000)) ∧ ((-1056474267/5000000000) ≤ Real.sin (3435/1024) ∧ Real.sin (3435/1024) ≤ (-2112948533/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-9078753439/10000000000) ≤ Real.cos (1387/512) ∧ Real.cos (1387/512) ≤ (-4539376719/5000000000)) ∧ ((16376571/39062500) ≤ Real.sin (1387/512) ∧ Real.sin (1387/512) ≤ (4192402177/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((1138143181/1250000000) ≤ Real.cos (873/2048) ∧ Real.cos (873/2048) ≤ (9105145449/10000000000)) ∧ ((4134770413/10000000000) ≤ Real.sin (873/2048) ∧ Real.sin (873/2048) ≤ (2067385207/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-4629819707/5000000000) ≤ Real.cos (7227/2048) ∧ Real.cos (7227/2048) ≤ (-9259639413/10000000000)) ∧ ((-3776119429/10000000000) ≤ Real.sin (7227/2048) ∧ Real.sin (7227/2048) ≤ (-944029857/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((9760672707/10000000000) ≤ Real.cos (12419/2048) ∧ Real.cos (12419/2048) ≤ (2440168177/2500000000)) ∧ ((-543672023/2500000000) ≤ Real.sin (12419/2048) ∧ Real.sin (12419/2048) ≤ (-2174688091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-3457442157/10000000000) ≤ Real.cos (985/512) ∧ Real.cos (985/512) ≤ (-864360539/2500000000)) ∧ ((4691644001/5000000000) ≤ Real.sin (985/512) ∧ Real.sin (985/512) ≤ (9383288003/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-1605183423/2000000000) ≤ Real.cos (7743/2048) ∧ Real.cos (7743/2048) ≤ (-4012958557/5000000000)) ∧ ((-298264373/500000000) ≤ Real.sin (7743/2048) ∧ Real.sin (7743/2048) ≤ (-5965287459/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((1622117249/2500000000) ≤ Real.cos (11097/2048) ∧ Real.cos (11097/2048) ≤ (6488468997/10000000000)) ∧ ((-1521837969/2000000000) ≤ Real.sin (11097/2048) ∧ Real.sin (11097/2048) ≤ (-1902297461/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((8252804701/10000000000) ≤ Real.cos (1229/2048) ∧ Real.cos (1229/2048) ≤ (4126402351/5000000000)) ∧ ((2823615349/5000000000) ≤ Real.sin (1229/2048) ∧ Real.sin (1229/2048) ≤ (5647230699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-1735591747/5000000000) ≤ Real.cos (3943/2048) ∧ Real.cos (3943/2048) ≤ (-3471183493/10000000000)) ∧ ((2344553331/2500000000) ≤ Real.sin (3943/2048) ∧ Real.sin (3943/2048) ≤ (375128533/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-9999799103/10000000000) ≤ Real.cos (6421/2048) ∧ Real.cos (6421/2048) ≤ (-4999899551/5000000000)) ∧ ((7923381/1250000000) ≤ Real.sin (6421/2048) ∧ Real.sin (6421/2048) ≤ (63387049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-4478346641/10000000000) ≤ Real.cos (2175/512) ∧ Real.cos (2175/512) ≤ (-55979333/125000000)) ∧ ((-8941163871/10000000000) ≤ Real.sin (2175/512) ∧ Real.sin (2175/512) ≤ (-894116387/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((4994849723/5000000000) ≤ Real.cos (12775/2048) ∧ Real.cos (12775/2048) ≤ (9989699447/10000000000)) ∧ ((-453767519/10000000000) ≤ Real.sin (12775/2048) ∧ Real.sin (12775/2048) ≤ (-226883759/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((6584410473/10000000000) ≤ Real.cos (1745/2048) ∧ Real.cos (1745/2048) ≤ (3292205237/5000000000)) ∧ ((3763161527/5000000000) ≤ Real.sin (1745/2048) ∧ Real.sin (1745/2048) ≤ (1505264611/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-124194667/1000000000) ≤ Real.cos (217/128) ∧ Real.cos (217/128) ≤ (-1241946669/10000000000)) ∧ ((62016117/62500000) ≤ Real.sin (217/128) ∧ Real.sin (217/128) ≤ (9922578721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-976379007/1000000000) ≤ Real.cos (215/64) ∧ Real.cos (215/64) ≤ (-9763790069/10000000000)) ∧ ((-1080324429/5000000000) ≤ Real.sin (215/64) ∧ Real.sin (215/64) ≤ (-2160648857/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 75 128 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 74 128 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-364368629/400000000) ≤ Real.cos (5563/2048) ∧ Real.cos (5563/2048) ≤ (-2277303931/2500000000)) ∧ ((2062897773/5000000000) ≤ Real.sin (5563/2048) ∧ Real.sin (5563/2048) ≤ (4125795547/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 75 128 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 74 128 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((9068453487/10000000000) ≤ Real.cos (891/2048) ∧ Real.cos (891/2048) ≤ (566778343/625000000)) ∧ ((33717083/80000000) ≤ Real.sin (891/2048) ∧ Real.sin (891/2048) ≤ (263414711/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 75 128 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 74 128 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-115231777/125000000) ≤ Real.cos (7249/2048) ∧ Real.cos (7249/2048) ≤ (-9218542159/10000000000)) ∧ ((-3875368429/10000000000) ≤ Real.sin (7249/2048) ∧ Real.sin (7249/2048) ≤ (-968842107/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 75 128 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 74 128 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((1957097309/2000000000) ≤ Real.cos (12443/2048) ∧ Real.cos (12443/2048) ≤ (4892743273/5000000000)) ∧ ((-257519813/1250000000) ≤ Real.sin (12443/2048) ∧ Real.sin (12443/2048) ≤ (-2060158503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 75 128 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 74 128 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((-3580843571/10000000000) ≤ Real.cos (3967/2048) ∧ Real.cos (3967/2048) ≤ (-358084357/1000000000)) ∧ ((466844619/500000000) ≤ Real.sin (3967/2048) ∧ Real.sin (3967/2048) ≤ (9336892381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 75 128 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 74 128 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-79436129/100000000) ≤ Real.cos (7771/2048) ∧ Real.cos (7771/2048) ≤ (-7943612899/10000000000)) ∧ ((-607445587/1000000000) ≤ Real.sin (7771/2048) ∧ Real.sin (7771/2048) ≤ (-6074455869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 75 128 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 74 128 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((6599231627/10000000000) ≤ Real.cos (11127/2048) ∧ Real.cos (11127/2048) ≤ (1649807907/2500000000)) ∧ ((-1878332737/2500000000) ≤ Real.sin (11127/2048) ∧ Real.sin (11127/2048) ≤ (-7513330947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 75 128 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 74 128 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((4083190999/5000000000) ≤ Real.cos (315/512) ∧ Real.cos (315/512) ≤ (8166381999/10000000000)) ∧ ((5771499377/10000000000) ≤ Real.sin (315/512) ∧ Real.sin (315/512) ≤ (2885749689/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 75 128 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 74 128 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((-14147813/39062500) ≤ Real.cos (497/256) ∧ Real.cos (497/256) ≤ (-3621840127/10000000000)) ∧ ((1864213229/2000000000) ≤ Real.sin (497/256) ∧ Real.sin (497/256) ≤ (4660533073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 75 128 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 74 128 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-4999736689/5000000000) ≤ Real.cos (6455/2048) ∧ Real.cos (6455/2048) ≤ (-9999473377/10000000000)) ∧ ((-102626351/10000000000) ≤ Real.sin (6455/2048) ∧ Real.sin (6455/2048) ≤ (-2052527/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 75 128 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 74 128 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-2162448511/5000000000) ≤ Real.cos (8735/2048) ∧ Real.cos (8735/2048) ≤ (-4324897021/10000000000)) ∧ ((-2254097183/2500000000) ≤ Real.sin (8735/2048) ∧ Real.sin (8735/2048) ≤ (-9016388731/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 75 128 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 74 128 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((5509560857/10000000000) ≤ Real.cos (5423/1024) ∧ Real.cos (5423/1024) ≤ (2754780429/5000000000)) ∧ ((-2086335591/2500000000) ≤ Real.sin (5423/1024) ∧ Real.sin (5423/1024) ≤ (-8345342363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 75 128 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 74 128 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((9996266699/10000000000) ≤ Real.cos (3203/512) ∧ Real.cos (3203/512) ≤ (99962667/100000000)) ∧ ((-68306329/2500000000) ≤ Real.sin (3203/512) ∧ Real.sin (3203/512) ≤ (-54645063/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 75 128 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 74 128 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((6443636517/10000000000) ≤ Real.cos (1783/2048) ∧ Real.cos (1783/2048) ≤ (3221818259/5000000000)) ∧ ((59743689/78125000) ≤ Real.sin (1783/2048) ∧ Real.sin (1783/2048) ≤ (7647192193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 75 128 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 74 128 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((-1425832673/10000000000) ≤ Real.cos (1755/1024) ∧ Real.cos (1755/1024) ≤ (-44557271/312500000)) ∧ ((1237228513/1250000000) ≤ Real.sin (1755/1024) ∧ Real.sin (1755/1024) ≤ (1979565621/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 75 128 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 74 128 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((-8063726139/10000000000) ≤ Real.cos (2569/1024) ∧ Real.cos (2569/1024) ≤ (-4031863069/5000000000)) ∧ ((5914078183/10000000000) ≤ Real.sin (2569/1024) ∧ Real.sin (2569/1024) ≤ (739259773/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 75 128 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 74 128 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-9928519287/10000000000) ≤ Real.cos (6679/2048) ∧ Real.cos (6679/2048) ≤ (-4964259643/5000000000)) ∧ ((-1193526193/10000000000) ≤ Real.sin (6679/2048) ∧ Real.sin (6679/2048) ≤ (-74595387/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 75 128 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 74 128 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-9754200783/10000000000) ≤ Real.cos (6889/2048) ∧ Real.cos (6889/2048) ≤ (-4877100391/5000000000)) ∧ ((-2203535137/10000000000) ≤ Real.sin (6889/2048) ∧ Real.sin (6889/2048) ≤ (-68860473/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-9139189357/10000000000) ≤ Real.cos (2789/1024) ∧ Real.cos (2789/1024) ≤ (-2284797339/2500000000)) ∧ ((507370949/1250000000) ≤ Real.sin (2789/1024) ∧ Real.sin (2789/1024) ≤ (4058967593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((2257240793/2500000000) ≤ Real.cos (455/1024) ∧ Real.cos (455/1024) ≤ (9028963173/10000000000)) ∧ ((859716791/2000000000) ≤ Real.sin (455/1024) ∧ Real.sin (455/1024) ≤ (1074645989/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-1835664113/2000000000) ≤ Real.cos (3635/1024) ∧ Real.cos (3635/1024) ≤ (-2294580141/2500000000)) ∧ ((-992422277/2500000000) ≤ Real.sin (3635/1024) ∧ Real.sin (3635/1024) ≤ (-3969689107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((9808956567/10000000000) ≤ Real.cos (12467/2048) ∧ Real.cos (12467/2048) ≤ (1226119571/1250000000)) ∧ ((-972673/5000000) ≤ Real.sin (12467/2048) ∧ Real.sin (12467/2048) ≤ (-1945345999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-1849543297/5000000000) ≤ Real.cos (3993/2048) ∧ Real.cos (3993/2048) ≤ (-3699086593/10000000000)) ∧ ((1858136253/2000000000) ≤ Real.sin (3993/2048) ∧ Real.sin (3993/2048) ≤ (4645340633/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-7859823887/10000000000) ≤ Real.cos (7799/2048) ∧ Real.cos (7799/2048) ≤ (-3929911943/5000000000)) ∧ ((-6182488859/10000000000) ≤ Real.sin (7799/2048) ∧ Real.sin (7799/2048) ≤ (-3091244429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((6704956417/10000000000) ≤ Real.cos (2789/512) ∧ Real.cos (2789/512) ≤ (3352478209/5000000000)) ∧ ((-7419134683/10000000000) ≤ Real.sin (2789/512) ∧ Real.sin (2789/512) ≤ (-3709567341/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((8078088247/10000000000) ≤ Real.cos (1291/2048) ∧ Real.cos (1291/2048) ≤ (1009761031/1250000000)) ∧ ((5894445713/10000000000) ≤ Real.sin (1291/2048) ∧ Real.sin (1291/2048) ≤ (2947222857/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-3013627/8000000) ≤ Real.cos (501/256) ∧ Real.cos (501/256) ≤ (-3767033749/10000000000)) ∧ ((9263339393/10000000000) ≤ Real.sin (501/256) ∧ Real.sin (501/256) ≤ (4631669697/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-999652171/1000000000) ≤ Real.cos (811/256) ∧ Real.cos (811/256) ≤ (-9996521709/10000000000)) ∧ ((-263730383/10000000000) ≤ Real.sin (811/256) ∧ Real.sin (811/256) ≤ (-131865191/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-4170184293/10000000000) ≤ Real.cos (4385/1024) ∧ Real.cos (4385/1024) ≤ (-1042546073/2500000000)) ∧ ((-1817796061/2000000000) ≤ Real.sin (4385/1024) ∧ Real.sin (4385/1024) ≤ (-568061269/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((1131079519/2000000000) ≤ Real.cos (5441/1024) ∧ Real.cos (5441/1024) ≤ (1413849399/2500000000)) ∧ ((-8247210319/10000000000) ≤ Real.sin (5441/1024) ∧ Real.sin (5441/1024) ≤ (-4123605159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((1999904981/2000000000) ≤ Real.cos (803/128) ∧ Real.cos (803/128) ≤ (4999762453/5000000000)) ∧ ((-97476529/10000000000) ≤ Real.sin (803/128) ∧ Real.sin (803/128) ≤ (-6092283/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((1260887039/2000000000) ≤ Real.cos (455/512) ∧ Real.cos (455/512) ≤ (1576108799/2500000000)) ∧ ((1552470249/2000000000) ≤ Real.sin (455/512) ∧ Real.sin (455/512) ≤ (3881175623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((-160922781/1000000000) ≤ Real.cos (887/512) ∧ Real.cos (887/512) ≤ (-1609227809/10000000000)) ∧ ((9869669997/10000000000) ≤ Real.sin (887/512) ∧ Real.sin (887/512) ≤ (4934834999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-817487889/1000000000) ≤ Real.cos (5177/2048) ∧ Real.cos (5177/2048) ≤ (-8174878889/10000000000)) ∧ ((2879728943/5000000000) ≤ Real.sin (5177/2048) ∧ Real.sin (5177/2048) ≤ (5759457887/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-9903992221/10000000000) ≤ Real.cos (3359/1024) ∧ Real.cos (3359/1024) ≤ (-495199611/500000000)) ∧ ((-10799741/78125000) ≤ Real.sin (3359/1024) ∧ Real.sin (3359/1024) ≤ (-1382366847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 76 128 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((18:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (24099/131072) :=
  rpow_hi 18 (by norm_num) (75/128) 75 128 (24099/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (19/32) 76 128 (730129/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((19:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2988481/16777216) :=
  rpow_hi 19 (by norm_num) (75/128) 75 128 (2988481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((-2436105781/2500000000) ≤ Real.cos (3449/1024) ∧ Real.cos (3449/1024) ≤ (-9744423123/10000000000)) ∧ ((-1123189431/5000000000) ≤ Real.sin (3449/1024) ∧ Real.sin (3449/1024) ≤ (-2246378861/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-4584336363/5000000000) ≤ Real.cos (5593/2048) ∧ Real.cos (5593/2048) ≤ (-366746909/400000000)) ∧ ((3991921899/10000000000) ≤ Real.sin (5593/2048) ∧ Real.sin (5593/2048) ≤ (39919219/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((8988695749/10000000000) ≤ Real.cos (929/2048) ∧ Real.cos (929/2048) ≤ (35954783/40000000)) ∧ ((2191081281/5000000000) ≤ Real.sin (929/2048) ∧ Real.sin (929/2048) ≤ (4382162563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((-9135148681/10000000000) ≤ Real.cos (1823/512) ∧ Real.cos (1823/512) ≤ (-228378717/250000000)) ∧ ((-2034026707/5000000000) ≤ Real.sin (1823/512) ∧ Real.sin (1823/512) ≤ (-4068053413/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt152 : ((9831079549/10000000000) ≤ Real.cos (12491/2048) ∧ Real.cos (12491/2048) ≤ (196621591/200000000)) ∧ ((-915133173/5000000000) ≤ Real.sin (12491/2048) ∧ Real.sin (12491/2048) ≤ (-366053269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp153 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt155 : ((-3816733439/10000000000) ≤ Real.cos (4019/2048) ∧ Real.cos (4019/2048) ≤ (-1908366719/5000000000)) ∧ ((4621486391/5000000000) ≤ Real.sin (4019/2048) ∧ Real.sin (4019/2048) ≤ (9242972783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-7774565737/10000000000) ≤ Real.cos (7827/2048) ∧ Real.cos (7827/2048) ≤ (-971820717/1250000000)) ∧ ((-3144683117/5000000000) ≤ Real.sin (7827/2048) ∧ Real.sin (7827/2048) ≤ (-6289366233/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((681291191/1000000000) ≤ Real.cos (5593/1024) ∧ Real.cos (5593/1024) ≤ (6812911911/10000000000)) ∧ ((-228753909/312500000) ≤ Real.sin (5593/1024) ∧ Real.sin (5593/1024) ≤ (-7320125087/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((3993971839/5000000000) ≤ Real.cos (661/1024) ∧ Real.cos (661/1024) ≤ (7987943679/10000000000)) ∧ ((3008020769/5000000000) ≤ Real.sin (661/1024) ∧ Real.sin (661/1024) ≤ (6016041539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp165 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt167 : ((-782261541/2000000000) ≤ Real.cos (505/256) ∧ Real.cos (505/256) ≤ (-488913463/1250000000)) ∧ ((920335113/1000000000) ≤ Real.sin (505/256) ∧ Real.sin (505/256) ≤ (9203351131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 73 128 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 72 128 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-2009362643/5000000000) ≤ Real.cos (2201/512) ∧ Real.cos (2201/512) ≤ (-803745057/2000000000)) ∧ ((-9156956213/10000000000) ≤ Real.sin (2201/512) ∧ Real.sin (2201/512) ≤ (-2289239053/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 73 128 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 72 128 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((2899743457/5000000000) ≤ Real.cos (5459/1024) ∧ Real.cos (5459/1024) ≤ (1159897383/2000000000)) ∧ ((-8146530031/10000000000) ≤ Real.sin (5459/1024) ∧ Real.sin (5459/1024) ≤ (-814653003/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 73 128 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 72 128 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((4999827003/5000000000) ≤ Real.cos (12885/2048) ∧ Real.cos (12885/2048) ≤ (9999654007/10000000000)) ∧ ((83185031/10000000000) ≤ Real.sin (12885/2048) ∧ Real.sin (12885/2048) ≤ (10398129/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 73 128 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 72 128 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((6163176193/10000000000) ≤ Real.cos (1857/2048) ∧ Real.cos (1857/2048) ≤ (3081588097/5000000000)) ∧ ((314999071/400000000) ≤ Real.sin (1857/2048) ∧ Real.sin (1857/2048) ≤ (984372097/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (73/128) 73 128 (3451397/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 72 128 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((-1792068943/10000000000) ≤ Real.cos (1793/1024) ∧ Real.cos (1793/1024) ≤ (-896034471/5000000000)) ∧ ((2459528523/2500000000) ≤ Real.sin (1793/1024) ∧ Real.sin (1793/1024) ≤ (9838114093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (73/128) 73 128 (416763/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 72 128 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-1656613447/2000000000) ≤ Real.cos (163/64) ∧ Real.cos (163/64) ≤ (-4141533617/5000000000)) ∧ ((2801374537/5000000000) ≤ Real.sin (163/64) ∧ Real.sin (163/64) ≤ (224109963/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (73/128) 73 128 (3227171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((18:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1650439/8388608) :=
  rpow_hi 18 (by norm_num) (9/16) 72 128 (1650439/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((-1234388201/1250000000) ≤ Real.cos (3379/1024) ∧ Real.cos (3379/1024) ≤ (-9875105607/10000000000)) ∧ ((-19694103/125000000) ≤ Real.sin (3379/1024) ∧ Real.sin (3379/1024) ≤ (-1575528239/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (73/128) 73 128 (3129179/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((19:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (200125/1048576) :=
  rpow_hi 19 (by norm_num) (9/16) 72 128 (200125/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((-257144803/400000000) ≤ Real.cos (8221/2048) ∧ Real.cos (8221/2048) ≤ (-3214310037/5000000000)) ∧ ((-7659820099/10000000000) ≤ Real.sin (8221/2048) ∧ Real.sin (8221/2048) ≤ (-3829910049/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (73/128) 73 128 (1519483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((20:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3110935/16777216) :=
  rpow_hi 20 (by norm_num) (9/16) 72 128 (3110935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((-190284569/10000000000) ≤ Real.cos (2403/512) ∧ Real.cos (2403/512) ≤ (-23785571/1250000000)) ∧ ((-4999094713/5000000000) ≤ Real.sin (2403/512) ∧ Real.sin (2403/512) ≤ (-399927577/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (73/128) 73 128 (2955571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((21:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1513359/8388608) :=
  rpow_hi 21 (by norm_num) (9/16) 72 128 (1513359/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((5882714321/10000000000) ≤ Real.cos (10939/2048) ∧ Real.cos (10939/2048) ≤ (2941357161/5000000000)) ∧ ((-505414713/625000000) ≤ Real.sin (10939/2048) ∧ Real.sin (10939/2048) ≤ (-8086635407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (73/128) 73 128 (719547/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((22:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2948543/16777216) :=
  rpow_hi 22 (by norm_num) (9/16) 72 128 (2948543/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((1896432413/2000000000) ≤ Real.cos (6103/1024) ∧ Real.cos (6103/1024) ≤ (4741081033/5000000000)) ∧ ((-3176256061/10000000000) ≤ Real.sin (6103/1024) ∧ Real.sin (6103/1024) ≤ (-158812803/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (73/128) 73 128 (2806139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((23:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (718933/4194304) :=
  rpow_hi 23 (by norm_num) (9/16) 72 128 (718933/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((75304361/78125000) ≤ Real.cos (69/256) ∧ Real.cos (69/256) ≤ (9638958209/10000000000)) ∧ ((2662796397/10000000000) ≤ Real.sin (69/256) ∧ Real.sin (69/256) ≤ (1331398199/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (73/128) 73 128 (2738847/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((24:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2807705/16777216) :=
  rpow_hi 24 (by norm_num) (9/16) 72 128 (2807705/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((-4866669179/5000000000) ≤ Real.cos (1727/512) ∧ Real.cos (1727/512) ≤ (-9733338357/10000000000)) ∧ ((-458786417/2000000000) ≤ Real.sin (1727/512) ∧ Real.sin (1727/512) ≤ (-573483021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt210 : ((-2299416063/2500000000) ≤ Real.cos (701/256) ∧ Real.cos (701/256) ≤ (-9197664251/10000000000)) ∧ ((3924662063/10000000000) ≤ Real.sin (701/256) ∧ Real.sin (701/256) ≤ (245291379/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt211 : ((8949833969/10000000000) ≤ Real.cos (947/2048) ∧ Real.cos (947/2048) ≤ (894983397/1000000000)) ∧ ((4460994499/10000000000) ≤ Real.sin (947/2048) ∧ Real.sin (947/2048) ≤ (8921989/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt212 : ((-9090922661/10000000000) ≤ Real.cos (3657/1024) ∧ Real.cos (3657/1024) ≤ (-454546133/500000000)) ∧ ((-2082974147/5000000000) ≤ Real.sin (3657/1024) ∧ Real.sin (3657/1024) ≤ (-4165948293/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt213 : ((9851852453/10000000000) ≤ Real.cos (12515/2048) ∧ Real.cos (12515/2048) ≤ (4925926227/5000000000)) ∧ ((-1714935347/10000000000) ≤ Real.sin (12515/2048) ∧ Real.sin (12515/2048) ≤ (-857467673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt214 : ((-786753029/2000000000) ≤ Real.cos (4045/2048) ∧ Real.cos (4045/2048) ≤ (-491720643/1250000000)) ∧ ((9193774621/10000000000) ≤ Real.sin (4045/2048) ∧ Real.sin (4045/2048) ≤ (4596887311/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt215 : ((-3843927193/5000000000) ≤ Real.cos (7855/2048) ∧ Real.cos (7855/2048) ≤ (-1537570877/2000000000)) ∧ ((-3197534009/5000000000) ≤ Real.sin (7855/2048) ∧ Real.sin (7855/2048) ≤ (-6395068017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt216 : ((6919405537/10000000000) ≤ Real.cos (701/128) ∧ Real.cos (701/128) ≤ (3459702769/5000000000)) ∧ ((-7219544793/10000000000) ≤ Real.sin (701/128) ∧ Real.sin (701/128) ≤ (-902443099/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt217 : ((7892971783/10000000000) ≤ Real.cos (677/1024) ∧ Real.cos (677/1024) ≤ (986621473/1250000000)) ∧ ((3070056857/5000000000) ≤ Real.sin (677/1024) ∧ Real.sin (677/1024) ≤ (1228022743/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt218 : ((-4059089723/10000000000) ≤ Real.cos (4073/2048) ∧ Real.cos (4073/2048) ≤ (-2029544861/5000000000)) ∧ ((9139135113/10000000000) ≤ Real.sin (4073/2048) ∧ Real.sin (4073/2048) ≤ (4569567557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt219 : ((-623909149/625000000) ≤ Real.cos (6555/2048) ∧ Real.cos (6555/2048) ≤ (-9982546383/10000000000)) ∧ ((-590565579/10000000000) ≤ Real.sin (6555/2048) ∧ Real.sin (6555/2048) ≤ (-295282789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt220 : ((-3861655107/10000000000) ≤ Real.cos (8839/2048) ∧ Real.cos (8839/2048) ≤ (-1930827553/5000000000)) ∧ ((-9224295087/10000000000) ≤ Real.sin (8839/2048) ∧ Real.sin (8839/2048) ≤ (-4612147543/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((371116011/625000000) ≤ Real.cos (10953/2048) ∧ Real.cos (10953/2048) ≤ (5937856177/10000000000)) ∧ ((-804623291/1000000000) ≤ Real.sin (10953/2048) ∧ Real.sin (10953/2048) ≤ (-8046232909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((4998262029/5000000000) ≤ Real.cos (27/1024) ∧ Real.cos (27/1024) ≤ (9996524059/10000000000)) ∧ ((65910331/2500000000) ≤ Real.sin (27/1024) ∧ Real.sin (27/1024) ≤ (10545653/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((1504001489/2500000000) ≤ Real.cos (1895/2048) ∧ Real.cos (1895/2048) ≤ (6016005957/10000000000)) ∧ ((1996992619/2500000000) ≤ Real.sin (1895/2048) ∧ Real.sin (1895/2048) ≤ (7987970477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-494769899/2500000000) ≤ Real.cos (3625/2048) ∧ Real.cos (3625/2048) ≤ (-395815919/2000000000)) ∧ ((392088243/400000000) ≤ Real.sin (3625/2048) ∧ Real.sin (3625/2048) ≤ (2450551519/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-1048531493/1250000000) ≤ Real.cos (5255/2048) ∧ Real.cos (5255/2048) ≤ (-8388251943/10000000000)) ∧ ((5444008571/10000000000) ≤ Real.sin (5255/2048) ∧ Real.sin (5255/2048) ≤ (1361002143/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-3138898801/5000000000) ≤ Real.cos (8261/2048) ∧ Real.cos (8261/2048) ≤ (-6277797601/10000000000)) ∧ ((-3891955077/5000000000) ≤ Real.sin (8261/2048) ∧ Real.sin (8261/2048) ≤ (-7783910153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((9899257/10000000000) ≤ Real.cos (9653/2048) ∧ Real.cos (9653/2048) ≤ (4949629/5000000000)) ∧ ((-9999995101/10000000000) ≤ Real.sin (9653/2048) ∧ Real.sin (9653/2048) ≤ (-99999951/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((1208683071/2000000000) ≤ Real.cos (2745/512) ∧ Real.cos (2745/512) ≤ (1510853839/2500000000)) ∧ ((-3983626829/5000000000) ≤ Real.sin (2745/512) ∧ Real.sin (2745/512) ≤ (-7967253657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((9546756173/10000000000) ≤ Real.cos (12249/2048) ∧ Real.cos (12249/2048) ≤ (4773378087/5000000000)) ∧ ((-1488241123/5000000000) ≤ Real.sin (12249/2048) ∧ Real.sin (12249/2048) ≤ (-595296449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((9580929471/10000000000) ≤ Real.cos (595/2048) ∧ Real.cos (595/2048) ≤ (149702023/156250000)) ∧ ((716143773/2500000000) ≤ Real.sin (595/2048) ∧ Real.sin (595/2048) ≤ (2864575093/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((6529109923/10000000000) ≤ Real.cos (55/64) ∧ Real.cos (55/64) ≤ (1632277481/2500000000)) ∧ ((3787173207/5000000000) ≤ Real.sin (55/64) ∧ Real.sin (55/64) ≤ (1514869283/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp233 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 25 (by norm_num) (73/128) 73 128 (668955/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((25:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (85749/524288) :=
  rpow_hi 25 (by norm_num) (9/16) 72 128 (85749/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt235 : ((1642864689/10000000000) ≤ Real.cos (2879/2048) ∧ Real.cos (2879/2048) ≤ (164286469/1000000000)) ∧ ((9864126703/10000000000) ≤ Real.sin (2879/2048) ∧ Real.sin (2879/2048) ≤ (616507919/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp236 : (2616631/16777216) ≤ (((26:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 26 (by norm_num) (73/128) 73 128 (2616631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((26:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1342047/8388608) :=
  rpow_hi 26 (by norm_num) (9/16) 72 128 (1342047/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt238 : ((-3526074061/10000000000) ≤ Real.cos (3955/2048) ∧ Real.cos (3955/2048) ≤ (-176303703/500000000)) ∧ ((9357713487/10000000000) ≤ Real.sin (3955/2048) ∧ Real.sin (3955/2048) ≤ (584857093/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp239 : (2560913/16777216) ≤ (((27:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 27 (by norm_num) (73/128) 73 128 (2560913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (((27:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2627715/16777216) :=
  rpow_hi 27 (by norm_num) (9/16) 72 128 (2627715/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt241 : ((-7625152237/10000000000) ≤ Real.cos (4993/2048) ∧ Real.cos (4993/2048) ≤ (-1906288059/2500000000)) ∧ ((3234851363/5000000000) ≤ Real.sin (4993/2048) ∧ Real.sin (4993/2048) ≤ (6469702727/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp242 : (313543/2097152) ≤ (((28:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 28 (by norm_num) (73/128) 73 128 (313543/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((28:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1287253/8388608) :=
  rpow_hi 28 (by norm_num) (9/16) 72 128 (1287253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt244 : ((-2442529043/2500000000) ≤ Real.cos (2997/1024) ∧ Real.cos (2997/1024) ≤ (-9770116171/10000000000)) ∧ ((213186069/1000000000) ≤ Real.sin (2997/1024) ∧ Real.sin (2997/1024) ≤ (2131860691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp245 : (614661/4194304) ≤ (((29:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 29 (by norm_num) (73/128) 73 128 (614661/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (((29:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2524187/16777216) :=
  rpow_hi 29 (by norm_num) (9/16) 72 128 (2524187/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt247 : ((-4835360709/5000000000) ≤ Real.cos (6961/2048) ∧ Real.cos (6961/2048) ≤ (-9670721417/10000000000)) ∧ ((-2545024021/10000000000) ≤ Real.sin (6961/2048) ∧ Real.sin (6961/2048) ≤ (-127251201/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp248 : (602891/4194304) ≤ (((30:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 30 (by norm_num) (73/128) 73 128 (602891/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((30:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2476507/16777216) :=
  rpow_hi 30 (by norm_num) (9/16) 72 128 (2476507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt250 : ((-3777549069/5000000000) ≤ Real.cos (7897/2048) ∧ Real.cos (7897/2048) ≤ (-7555098137/10000000000)) ∧ ((-3275686651/5000000000) ≤ Real.sin (7897/2048) ∧ Real.sin (7897/2048) ≤ (-6551373301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp251 : (2366885/16777216) ≤ (((31:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 31 (by norm_num) (73/128) 73 128 (2366885/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((31:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2431249/16777216) :=
  rpow_hi 31 (by norm_num) (9/16) 72 128 (2431249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt253 : ((-4023195977/10000000000) ≤ Real.cos (8803/2048) ∧ Real.cos (8803/2048) ≤ (-502899497/1250000000)) ∧ ((-9154992853/10000000000) ≤ Real.sin (8803/2048) ∧ Real.sin (8803/2048) ≤ (-2288748213/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp254 : (2324415/16777216) ≤ (((32:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 32 (by norm_num) (73/128) 73 128 (2324415/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((32:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2388215/16777216) :=
  rpow_hi 32 (by norm_num) (9/16) 72 128 (2388215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt256 : ((2834609/200000000) ≤ Real.cos (605/128) ∧ Real.cos (605/128) ≤ (141730451/10000000000)) ∧ ((-4999497787/5000000000) ≤ Real.sin (605/128) ∧ Real.sin (605/128) ≤ (-9998995573/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp257 : (1141989/8388608) ≤ (((33:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 33 (by norm_num) (73/128) 73 128 (1141989/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((33:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (2347233/16777216) :=
  rpow_hi 33 (by norm_num) (9/16) 72 128 (2347233/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 74 128 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 73 128 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 74 128 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 73 128 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 74 128 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 73 128 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 74 128 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 73 128 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 74 128 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 73 128 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 74 128 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 73 128 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 74 128 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 73 128 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 74 128 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 73 128 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (37/64) 74 128 (3155115/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((18:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (403397/2097152) :=
  rpow_hi 18 (by norm_num) (73/128) 73 128 (403397/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (37/64) 74 128 (3058019/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((19:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (97787/524288) :=
  rpow_hi 19 (by norm_num) (73/128) 73 128 (97787/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (37/64) 74 128 (742167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((20:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3038971/16777216) :=
  rpow_hi 20 (by norm_num) (73/128) 73 128 (3038971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (37/64) 74 128 (2886101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((21:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (369447/2097152) :=
  rpow_hi 21 (by norm_num) (73/128) 73 128 (369447/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (37/64) 74 128 (2809515/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((22:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2878193/16777216) :=
  rpow_hi 22 (by norm_num) (73/128) 73 128 (2878193/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (37/64) 74 128 (1369117/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((23:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (21923/131072) :=
  rpow_hi 23 (by norm_num) (73/128) 73 128 (21923/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (37/64) 74 128 (2671683/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((24:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (684713/4194304) :=
  rpow_hi 24 (by norm_num) (73/128) 73 128 (684713/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (326171/2097152) ≤ (((25:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 25 (by norm_num) (37/64) 74 128 (326171/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((25:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2675825/16777216) :=
  rpow_hi 25 (by norm_num) (73/128) 73 128 (2675825/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (637717/4194304) ≤ (((26:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 26 (by norm_num) (37/64) 74 128 (637717/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((26:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (654159/4194304) :=
  rpow_hi 26 (by norm_num) (73/128) 73 128 (654159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (3557/256) ≤ t) (h4 : t ≤ (56939/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3557/256) ≤ t ∧ t ≤ (56939/4096) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1232762260624206399/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19733553656976663563/2048000000000000000) := imul_nn (1232762260624206399/128000000000000000) (19733553656976663563/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1755195/524288) (1757637/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6861/2048) (1221/524288) (by norm_num) hx2
  have hc2r : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889283723/5000000000) := cos_encl2 _ (6861/2048) (isub (-2447058849/2500000000) (-4889283723/5000000000) (imul_py (-9783414687/10000000000) (-1956677631/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4820709/10000000000) (4820709/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511796299/2500000000) := sin_encl2 _ (6861/2048) (iadd (-2092759467/10000000000) (-511796299/2500000000) (imul_py (-2069975139/10000000000) (-517492381/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2848041/1250000000) (2848041/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2447058849/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4889283723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2092759467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-511796299/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-815135409/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-647945637/1000000000) := imul_px (-815135409/1250000000) (-647945637/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-348557687/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-169562761/1250000000) := imul_px (-348557687/2500000000) (-169562761/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (434864591/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (352054363/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-348557687/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-169562761/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1953881955394576073/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62553885104524134061/4096000000000000000) := imul_nn (1953881955394576073/128000000000000000) (62553885104524134061/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (707351/262144) (709353/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2767/1024) (1001/262144) (by norm_num) hx3
  have hc3r : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2258392803/2500000000) := cos_encl2 _ (2767/1024) (isub (-2266531971/2500000000) (-2258392803/2500000000) (imul_py (-4524941269/5000000000) (-4524908279/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8122673/5000000000) (8122673/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2144461307/5000000000) := sin_encl2 _ (2767/1024) (iadd (2109888713/5000000000) (2144461307/5000000000) (imul_nn (4254334511/10000000000) (4254365529/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-6911417/2000000000) (6911417/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2266531971/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2258392803/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2109888713/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2144461307/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2381380181/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4705097361/10000000000) := imul_px (-2381380181/5000000000) (-4705097361/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1098926613/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2253124033/10000000000) := imul_nn (1098926613/5000000000) (2253124033/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-641921817/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1184553731/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (401811239/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (179324389/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2465524521250066803/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3946710731392804621/204800000000000000) := imul_nn (2465524521250066803/128000000000000000) (3946710731392804621/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (216191/524288) (221057/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (427/1024) (2433/524288) (by norm_num) hx4
  have hc4r : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1832381533/2000000000) := cos_encl2 _ (427/1024) (isub (9124219389/10000000000) (1832381533/2000000000) (imul_nn (4571507151/5000000000) (571444547/625000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18794913/10000000000) (18794913/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (511568933/1250000000) := sin_encl2 _ (427/1024) (iadd (4007649173/10000000000) (511568933/1250000000) (imul_nn (4050078513/10000000000) (1012530531/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-2121467/500000000) (2121467/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9124219389/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1832381533/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4007649173/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (511568933/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1001526541/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4066460117/10000000000) := imul_nn (1001526541/2500000000) (4066460117/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1759610041/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (113528467/625000000) := imul_nn (1759610041/10000000000) (113528467/625000000) hp4 hs4 (by norm_num)
  have hS4 : (272226253/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1440953193/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2563232519/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2713077417/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5724770654524775019/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9163978529613589561/409600000000000000) := imul_nn (5724770654524775019/256000000000000000) (9163978529613589561/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1841661/524288) (1847299/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7205/2048) (2819/524288) (by norm_num) hx5
  have hc5r : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9279766223/10000000000) := cos_encl2 _ (7205/2048) (isub (-4659717839/5000000000) (-9279766223/10000000000) (imul_py (-1859933633/2000000000) (-1162441717/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-19767513/10000000000) (19767513/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1813189471/5000000000) := sin_encl2 _ (7205/2048) (iadd (-3726437293/10000000000) (-1813189471/5000000000) (imul_py (-367643469/1000000000) (-735276309/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-50002603/10000000000) (50002603/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4659717839/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9279766223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3726437293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1813189471/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1814709123/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1784404939/5000000000) := imul_px (-1814709123/5000000000) (-1784404939/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-725623309/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1394631791/10000000000) := imul_px (-725623309/5000000000) (-1394631791/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-226788929/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-171725873/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1111985901/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (659222813/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6373288432040869397/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20404198483685379871/819200000000000000) := imul_nn (6373288432040869397/256000000000000000) (20404198483685379871/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6339795/1048576) (6352685/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12395/2048) (6445/1048576) (by norm_num) hx6
  have hc6r : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218573393/1250000000) := cos_encl2 _ (12395/2048) (isub (4860132949/5000000000) (1218573393/1250000000) (imul_nn (9734334581/10000000000) (9734518461/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-14068683/10000000000) (14068683/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2229043251/10000000000) := sin_encl2 _ (12395/2048) (iadd (-2348751581/10000000000) (-2229043251/10000000000) (imul_py (-457783807/2000000000) (-2288875797/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-29916273/5000000000) (29916273/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4860132949/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1218573393/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2348751581/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2229043251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (335467683/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (682376161/2000000000) := imul_nn (335467683/1000000000) (682376161/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-822033011/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-384645843/5000000000) := imul_px (-822033011/10000000000) (-384645843/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1223760557/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2724977313/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (28995289/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (27457697/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6921602400186426103/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27699544494277799889/1024000000000000000) := imul_nn (6921602400186426103/256000000000000000) (27699544494277799889/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (998593/524288) (1005375/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1957/1024) (3391/524288) (by norm_num) hx7
  have hc7r : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163850237/500000000) := cos_encl2 _ (1957/1024) (isub (-27192091/80000000) (-163850237/500000000) (imul_py (-417255371/1250000000) (-3337973147/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-60968407/10000000000) (60968407/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1889602769/2000000000) := sin_encl2 _ (1957/1024) (iadd (9404636959/10000000000) (1889602769/2000000000) (imul_nn (4713113409/5000000000) (4713211993/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-21589859/10000000000) (21589859/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-27192091/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-163850237/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9404636959/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1889602769/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-217374281/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1032048073/10000000000) := imul_px (-217374281/2000000000) (-1032048073/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1480931251/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3021106713/10000000000) := imul_nn (1480931251/5000000000) (3021106713/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1360649709/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (42323231/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (101619231/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3570260653/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7396573563751850857/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118401321941758914653/4096000000000000000) := imul_nn (7396573563751850857/256000000000000000) (118401321941758914653/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3942773/1048576) (3957387/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7715/2048) (7307/1048576) (by norm_num) hx8
  have hc8r : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-504107733/625000000) := cos_encl2 _ (7715/2048) (isub (-8147521733/10000000000) (-504107733/625000000) (imul_py (-8106721147/10000000000) (-4053262157/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-20400293/5000000000) (20400293/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2899185101/5000000000) := sin_encl2 _ (7715/2048) (iadd (-5911495707/10000000000) (-2899185101/5000000000) (imul_py (-1171000807/2000000000) (-2927430937/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7061459/1250000000) (7061459/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8147521733/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-504107733/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5911495707/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2899185101/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2409192179/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2346569441/10000000000) := imul_px (-2409192179/10000000000) (-2346569441/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-437001879/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-421731477/2500000000) := imul_px (-437001879/2500000000) (-421731477/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-104854247/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-653640201/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (375951969/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (376666949/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1953881955395401297/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125107770208997763229/4096000000000000000) := imul_nn (1953881955395401297/64000000000000000) (125107770208997763229/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2829301/524288) (2837003/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (11067/2048) (3851/524288) (by norm_num) hx9
  have hc9r : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1286579449/2000000000) := cos_encl2 _ (11067/2048) (isub (3159779489/5000000000) (1286579449/2000000000) (imul_nn (6376142107/10000000000) (1594078529/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-56583129/10000000000) (56583129/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3828186453/5000000000) := sin_encl2 _ (11067/2048) (iadd (-1550050263/2000000000) (-3828186453/5000000000) (imul_py (-1540683203/2000000000) (-3851604103/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-468353/100000000) (468353/100000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3159779489/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1286579449/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1550050263/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3828186453/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1714371783/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (887667617/5000000000) := imul_nn (1714371783/10000000000) (887667617/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-427779077/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-519255763/2500000000) := imul_px (-427779077/2000000000) (-519255763/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (665829313/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1121695033/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-635087509/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-193688307/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (819029517577649227/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65553446305019387391/2048000000000000000) := imul_nn (819029517577649227/25600000000000000) (65553446305019387391/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (605367/1048576) (621385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (599/1024) (8009/1048576) (by norm_num) hx10
  have hc10r : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4189755467/5000000000) := cos_encl2 _ (599/1024) (isub (4147459491/5000000000) (4189755467/5000000000) (imul_nn (104213667/125000000) (2084334139/2500000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-21087189/5000000000) (21087189/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5585348541/10000000000) := sin_encl2 _ (599/1024) (iadd (682228337/1250000000) (5585348541/10000000000) (imul_nn (2760753543/5000000000) (5521668151/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-6368039/1000000000) (6368039/1000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4147459491/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4189755467/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (682228337/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5585348541/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2113790271/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2174109717/10000000000) := imul_nn (2113790271/10000000000) (2174109717/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1390815389/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1449149077/10000000000) := imul_nn (1390815389/10000000000) (1449149077/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (10857889/39062500) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (13183219/40000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (18893197/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (125546077/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4264656742670236369/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136533758937917235957/4096000000000000000) := imul_nn (4264656742670236369/128000000000000000) (136533758937917235957/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1994077/1048576) (2010787/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3911/2048) (8355/1048576) (by norm_num) hx11
  have hc11r : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3248977481/10000000000) := cos_encl2 _ (3911/2048) (isub (-3399379299/10000000000) (-3248977481/10000000000) (imul_py (-3324231153/10000000000) (-3324125627/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-37574073/5000000000) (37574073/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9457790887/10000000000) := sin_encl2 _ (3911/2048) (iadd (9404516887/10000000000) (9457790887/10000000000) (imul_nn (294718881/312500000) (4715651791/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-5297461/2000000000) (5297461/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3399379299/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3248977481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9404516887/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9457790887/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-834082299/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-782383287/10000000000) := imul_px (-834082299/10000000000) (-782383287/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2264693087/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1160296523/5000000000) := imul_nn (2264693087/10000000000) (1160296523/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (389107457/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2513421463/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3020420967/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (447006727/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (8838812953292583091/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141488099732329778527/4096000000000000000) := imul_nn (8838812953292583091/256000000000000000) (141488099732329778527/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1630657/524288) (1639487/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6387/2048) (4415/524288) (by norm_num) hx12
  have hc12r : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999016547/2000000000) := cos_encl2 _ (6387/2048) (isub (-9999300449/10000000000) (-1999016547/2000000000) (imul_py (-9997368827/10000000000) (-9997014357/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-965811/5000000000) (965811/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62714053/2000000000) := sin_encl2 _ (6387/2048) (iadd (72593779/5000000000) (62714053/2000000000) (imul_nn (57343711/2500000000) (229382979/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-42093643/5000000000) (42093643/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9999300449/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1999016547/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (72593779/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (62714053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2331509199/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2285716177/10000000000) := imul_px (-2331509199/10000000000) (-2285716177/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (33202081/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (73114311/10000000000) := imul_nn (33202081/10000000000) (73114311/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-192985957/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (113852643/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (381702881/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3649168127/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (9123524864487350643/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14604565146455330177/409600000000000000) := imul_nn (9123524864487350643/256000000000000000) (14604565146455330177/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4427967/1048576) (4446017/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4333/1024) (9025/1048576) (by norm_num) hx13
  have hc13r : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-284355207/625000000) := cos_encl2 _ (4333/1024) (isub (-2351232653/5000000000) (-284355207/625000000) (imul_py (-925231997/2000000000) (-4625988633/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-76305321/10000000000) (76305321/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412721147/5000000000) := sin_encl2 _ (4333/1024) (iadd (-2226351141/2500000000) (-4412721147/5000000000) (imul_py (-4432793809/5000000000) (-221631481/250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-19908473/5000000000) (19908473/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2351232653/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-284355207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2226351141/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4412721147/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-523112049/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-496074653/5000000000) := imul_px (-523112049/5000000000) (-496074653/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-495327889/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1924563941/10000000000) := imul_px (-495327889/2500000000) (-1924563941/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-358049003/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-38222201/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (268077873/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (862302093/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (117339086517976703/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18783160661376759841/512000000000000000) := imul_nn (117339086517976703/3200000000000000) (18783160661376759841/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2753833/524288) (2762967/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10775/2048) (4567/524288) (by norm_num) hx14
  have hc14r : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1058261423/2000000000) := cos_encl2 _ (10775/2048) (isub (5142479331/10000000000) (1058261423/2000000000) (imul_nn (5216794257/10000000000) (5216992189/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-37157463/5000000000) (37157463/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8485526721/10000000000) := sin_encl2 _ (10775/2048) (iadd (-4288369693/5000000000) (-8485526721/10000000000) (imul_py (-8531294891/10000000000) (-533185701/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-9088899/2000000000) (9088899/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5142479331/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1058261423/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4288369693/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8485526721/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1073145633/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (140900921/1250000000) := imul_nn (1073145633/10000000000) (140900921/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1827103137/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-442695311/2500000000) := imul_px (-1827103137/10000000000) (-442695311/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-359050379/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (90690837/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-150958329/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-23088529/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (9632534565317220947/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602319025002381401/16000000000000000) := imul_nn (9632534565317220947/256000000000000000) (602319025002381401/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6512871/1048576) (6531865/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12739/2048) (9497/1048576) (by norm_num) hx15
  have hc15r : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (199717593/200000000) := cos_encl2 _ (12739/2048) (isub (9974071321/10000000000) (199717593/200000000) (imul_nn (155933919/156250000) (1996036031/2000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1139899/2000000000) (1139899/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107774361/2000000000) := sin_encl2 _ (12739/2048) (iadd (-719679499/10000000000) (-107774361/2000000000) (imul_py (-314644279/5000000000) (-314631373/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90390941/10000000000) (90390941/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9974071321/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (199717593/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-719679499/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-107774361/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1997873447/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (510752687/2500000000) := imul_nn (1997873447/10000000000) (510752687/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-147239203/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-2698491/250000000) := imul_px (-147239203/10000000000) (-2698491/250000000) hp15 hs15 (by norm_num)
  have hS15 : (409705767/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (150360881/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1761779/19531250) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-77058349/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (4931049042501780497/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39467107313915462691/1024000000000000000) := imul_nn (4931049042501780497/128000000000000000) (39467107313915462691/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (864765/1048576) (884227/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (427/512) (9731/1048576) (by norm_num) hx16
  have hc16r : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (848504087/1250000000) := cos_encl2 _ (427/512) (isub (1662570569/2500000000) (848504087/1250000000) (imul_nn (1343802563/2000000000) (6719302157/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-68730539/10000000000) (68730539/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7468501147/10000000000) := sin_encl2 _ (427/512) (iadd (7343469229/10000000000) (7468501147/10000000000) (imul_nn (7405825729/10000000000) (7406144647/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-124713/20000000) (124713/20000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1662570569/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (848504087/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7343469229/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7468501147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1282016167/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (83576703/625000000) := imul_nn (1282016167/10000000000) (83576703/625000000) hp16 hc16 (by norm_num)
  have hi16 : (283129223/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (147127801/1000000000) := imul_nn (283129223/2000000000) (147127801/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (584167847/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (14621099/39062500) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (513615267/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (41161291/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (2519434966201154183/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161320334597267843229/4096000000000000000) := imul_nn (2519434966201154183/64000000000000000) (161320334597267843229/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (873881/524288) (883815/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3433/2048) (4967/524288) (by norm_num) hx17
  have hc17r : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479259387/5000000000) := cos_encl2 _ (3433/2048) (isub (-35843409/312500000) (-479259387/5000000000) (imul_py (-526388777/5000000000) (-263182577/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47105767/5000000000) (47105767/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9954402367/10000000000) := sin_encl2 _ (3433/2048) (iadd (1986801697/2000000000) (9954402367/10000000000) (imul_nn (994398229/1000000000) (4972214281/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-1994761/2000000000) (1994761/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-35843409/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-479259387/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1986801697/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9954402367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-109034379/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-178246603/10000000000) := imul_px (-109034379/5000000000) (-178246603/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1847332903/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1892558683/10000000000) := imul_nn (1847332903/10000000000) (1892558683/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2702770477/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3564754741/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (236094817/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (641943999/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-73801563/500000000) (-549000253/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (32804268127/10000000000) (44618712597/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-1853584443/5000000000) (-3030192251/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (27621067981/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (253065749/62500000) := iadd (27621067981/10000000000) (253065749/62500000) (iadd (31328236867/10000000000) (43520712091/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18776864427/5000000000) (49554094287/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-664512343/5000000000) (-479567597/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (31404659351/10000000000) (32173497611/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (6339366437/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (9739229811/5000000000) := isub (6339366437/10000000000) (9739229811/5000000000) (isub (2407054003/625000000) (50883118973/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (36206341/5000000000) (5643381/625000000) hM hr17 (by norm_num)
  have u2 := imul_nn (25667824749/10000000000) (13154345563/5000000000) hT hi17 (by norm_num)
  have hY := iadd (25740237431/10000000000) (13199492611/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1515700319/5000000000) (-495330599/2000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-39181879/500000000) (-750478991/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-2280921647/10000000000) (-338603083/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-967435357869/5000000000) (-386592071533/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4776245117/2000000000) (26064605713/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (8613590437/2500000000) (10548371347/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2205828689/5000000000) (4932879587/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (19433009563/5000000000) (1885054599/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-28419381/500000000) (-425674733/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-91546409339/2500000000) (-35708212689/1000000000) hw hi17 (by norm_num)
  have hZI := isub (35651373927/1000000000) (365759962623/10000000000) g3 g4 (by norm_num)
  have hPR2 : (14612095071/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (27851412719/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (558343157/625000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (70037067/31250000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14612095071/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (558343157/625000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (75/128) (19/32) (56939/4096) (3189731/16777216) (14612095071/10000000000) (558343157/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (56939/4096) ≤ t) (h4 : t ≤ (28483/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56939/4096) ≤ t ∧ t ≤ (28483/2048) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19733553656924849073/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9871455571957117411/1024000000000000000) := imul_nn (19733553656924849073/2048000000000000000) (9871455571957117411/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3514905/1048576) (3519975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3435/1024) (2535/1048576) (by norm_num) hx2
  have hc2r : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9769086923/10000000000) := cos_encl2 _ (3435/1024) (isub (-2444832967/2500000000) (-9769086923/10000000000) (imul_py (-4887111839/5000000000) (-9774195113/10000000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-510819/1000000000) (510819/1000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044656271/5000000000) := sin_encl2 _ (3435/1024) (iadd (-42731567/200000000) (-1044656271/5000000000) (imul_py (-1056474267/5000000000) (-1056471179/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-2953727/1250000000) (2953727/1250000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2444832967/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9769086923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-42731567/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1044656271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1303030319/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1618293601/2500000000) := imul_px (-1303030319/2000000000) (-1618293601/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-177927951/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-86526027/625000000) := imul_px (-177927951/1250000000) (-86526027/625000000) hp2 hs2 (by norm_num)
  have hS2 : (696969681/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (881706399/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-177927951/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-86526027/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31276942552210224071/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31291773818159098517/2048000000000000000) := imul_nn (31276942552210224071/2048000000000000000) (31291773818159098517/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2836555/1048576) (2844597/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1387/512) (4021/1048576) (by norm_num) hx3
  have hc3r : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9062609977/10000000000) := cos_encl2 _ (1387/512) (isub (-9094830147/10000000000) (-9062609977/10000000000) (imul_py (-9078753439/10000000000) (-1815737337/2000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-4019177/2500000000) (4019177/2500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (845443339/2000000000) := sin_encl2 _ (1387/512) (iadd (4157556833/10000000000) (845443339/2000000000) (imul_nn (4192371351/10000000000) (4192402177/10000000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-17407259/5000000000) (17407259/5000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9094830147/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9062609977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4157556833/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (845443339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-955567737/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4720222079/10000000000) := imul_px (-955567737/2000000000) (-4720222079/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2165445893/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2220707713/10000000000) := imul_nn (2165445893/10000000000) (2220707713/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-32324757/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1193396483/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (148404457/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (836291281/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39467107313876174781/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1974291114390158837/102400000000000000) := imul_nn (39467107313876174781/2048000000000000000) (1974291114390158837/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (110491/262144) (112997/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (873/2048) (1253/262144) (by norm_num) hx4
  have hc4r : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (912490889/1000000000) := cos_encl2 _ (873/2048) (isub (2271319499/2500000000) (912490889/1000000000) (imul_nn (9105041437/10000000000) (9105145449/10000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-19763441/10000000000) (19763441/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4178291331/10000000000) := sin_encl2 _ (873/2048) (iadd (4091202263/10000000000) (4178291331/10000000000) (imul_nn (206736159/500000000) (2067385207/5000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-43520917/10000000000) (43520917/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2271319499/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (912490889/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (4091202263/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4178291331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (997252111/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4050038423/10000000000) := imul_nn (997252111/2500000000) (4050038423/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1796295103/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1854510619/10000000000) := imul_nn (1796295103/10000000000) (1854510619/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (674004541/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (142832097/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (634579347/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (26908019/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91639785296032095813/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4584162005988582017/204800000000000000) := imul_nn (91639785296032095813/4096000000000000000) (4584162005988582017/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1847295/524288) (1852929/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7227/2048) (2817/524288) (by norm_num) hx5
  have hc5r : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-461960833/500000000) := cos_encl2 _ (7227/2048) (isub (-2319982127/2500000000) (-461960833/500000000) (imul_py (-4629819707/5000000000) (-4629752877/5000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-10144547/5000000000) (10144547/5000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-931578217/2500000000) := sin_encl2 _ (7227/2048) (iadd (-1912935741/5000000000) (-931578217/2500000000) (imul_py (-3776119429/10000000000) (-3776064921/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-49752053/10000000000) (49752053/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2319982127/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-461960833/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1912935741/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-931578217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3614032331/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1776607669/5000000000) := imul_px (-3614032331/10000000000) (-1776607669/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1489970879/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-44783261/312500000) := imul_px (-1489970879/10000000000) (-44783261/312500000) hp5 hs5 (by norm_num)
  have hS5 : (-918014167/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-348286699/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1048346509/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (314434387/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102020992418323042619/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10206936992409608087/409600000000000000) := imul_nn (102020992418323042619/4096000000000000000) (10206936992409608087/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6352179/1048576) (6364877/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12419/2048) (6349/1048576) (by norm_num) hx6
  have hc6r : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (488692009/500000000) := cos_encl2 _ (12419/2048) (isub (4873663157/5000000000) (488692009/500000000) (imul_nn (4880246893/5000000000) (2440168177/2500000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-822967/625000000) (822967/625000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1057774271/5000000000) := sin_encl2 _ (12419/2048) (iadd (-2233787777/10000000000) (-1057774271/5000000000) (imul_py (-543672023/2500000000) (-2174648227/10000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-11819937/2000000000) (11819937/2000000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4873663157/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (488692009/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2233787777/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1057774271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3364015973/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (684143809/2000000000) := imul_nn (3364015973/10000000000) (684143809/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-15635943/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-365061087/5000000000) := imul_px (-15635943/200000000) (-365061087/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1223000903/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2724145647/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (266549359/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (263807687/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110798177977007285881/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13856339693891964633/512000000000000000) := imul_nn (110798177977007285881/4096000000000000000) (13856339693891964633/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (251295/131072) (253025/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (985/512) (865/131072) (by norm_num) hx7
  have hc7r : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-848860637/2500000000) := cos_encl2 _ (985/512) (isub (-140774659/400000000) (-848860637/2500000000) (imul_py (-3457442157/10000000000) (-1728683433/5000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-30962159/5000000000) (30962159/5000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4703052569/5000000000) := sin_encl2 _ (985/512) (iadd (4680133267/5000000000) (4703052569/5000000000) (imul_nn (9383083669/10000000000) (9383288003/10000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-4563427/2000000000) (4563427/2000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-140774659/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-848860637/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4680133267/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4703052569/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1125356277/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-21386969/200000000) := imul_px (-1125356277/10000000000) (-21386969/200000000) hp7 hc7 (by norm_num)
  have hi7 : (1151519/3906250) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3007705941/10000000000) := imul_nn (1151519/3906250) (3007705941/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1320645529/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1654797197/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3214437999/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (707064263/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118401321941654944039/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59228733431692147141/2048000000000000000) := imul_nn (118401321941654944039/4096000000000000000) (59228733431692147141/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1978573/524288) (1985843/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7743/2048) (3635/524288) (by norm_num) hx8
  have hc8r : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-998045701/1250000000) := cos_encl2 _ (7743/2048) (isub (-201681893/250000000) (-998045701/1250000000) (imul_py (-1605183423/2000000000) (-8025724213/10000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-8271721/2000000000) (8271721/2000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5909498697/10000000000) := sin_encl2 _ (7743/2048) (iadd (-376308303/625000000) (-5909498697/10000000000) (imul_py (-298264373/500000000) (-1193028817/2000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-13911347/2500000000) (13911347/2500000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-201681893/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-998045701/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-376308303/625000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5909498697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-149091483/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1161449919/5000000000) := imul_px (-149091483/625000000) (-1161449919/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-71214707/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1719256637/10000000000) := imul_px (-71214707/400000000) (-1719256637/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1064818199/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-668102641/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (358517581/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (908032339/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31276942552223433919/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62583547636292932613/2048000000000000000) := imul_nn (31276942552223433919/1024000000000000000) (62583547636292932613/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5673997/1048576) (5689331/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (11097/2048) (7667/1048576) (by norm_num) hx9
  have hc9r : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6544106031/10000000000) := cos_encl2 _ (11097/2048) (isub (1608164629/2500000000) (6544106031/10000000000) (imul_nn (129765911/200000000) (6488468997/10000000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-27818517/5000000000) (27818517/5000000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1512308783/2000000000) := sin_encl2 _ (11097/2048) (iadd (-7656632369/10000000000) (-1512308783/2000000000) (imul_py (-1521837969/2000000000) (-7608986439/10000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-11860631/2500000000) (11860631/2500000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1608164629/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6544106031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7656632369/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1512308783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1745053459/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1806026363/10000000000) := imul_nn (1745053459/10000000000) (1806026363/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1056529329/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-256412227/1250000000) := imul_px (-1056529329/5000000000) (-256412227/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (34011763/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (568961861/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-339494167/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-117616569/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13110689260993469029/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32792265601887409527/1024000000000000000) := imul_nn (13110689260993469029/409600000000000000) (32792265601887409527/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (621195/1048576) (637301/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1229/2048) (8053/1048576) (by norm_num) hx10
  have hc10r : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8296175091/10000000000) := cos_encl2 _ (1229/2048) (isub (820919093/1000000000) (8296175091/10000000000) (imul_nn (8252561319/10000000000) (4126402351/5000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-43370389/10000000000) (43370389/10000000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2855305869/5000000000) := sin_encl2 _ (1229/2048) (iadd (2791841559/5000000000) (2855305869/5000000000) (imul_nn (5647064157/10000000000) (5647230699/10000000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-63381039/10000000000) (63381039/10000000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (820919093/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8296175091/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2791841559/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2855305869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2091944233/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2152487779/10000000000) := imul_nn (2091944233/10000000000) (2152487779/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (711443661/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (92603081/625000000) := imul_nn (711443661/5000000000) (92603081/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2772179493/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3290411501/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (185974747/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (623208079/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68266879468906547263/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68299251055141408029/2048000000000000000) := imul_nn (68266879468906547263/2048000000000000000) (68299251055141408029/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2010395/1048576) (2027237/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3943/2048) (8421/1048576) (by norm_num) hx11
  have hc11r : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697878071/5000000000) := cos_encl2 _ (3943/2048) (isub (-3546498907/10000000000) (-1697878071/5000000000) (imul_py (-1735591747/5000000000) (-694214311/2000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-75315413/10000000000) (75315413/10000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9406090023/10000000000) := sin_encl2 _ (3943/2048) (iadd (9350034201/10000000000) (9406090023/10000000000) (imul_nn (9377910899/10000000000) (375128533/400000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-13938349/5000000000) (13938349/5000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3546498907/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1697878071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9350034201/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9406090023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-108772503/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-408864461/5000000000) := imul_px (-108772503/1250000000) (-408864461/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2251573161/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (57697689/250000000) := imul_nn (2251573161/10000000000) (57697689/250000000) hp11 hs11 (by norm_num)
  have hS11 : (1901999469/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2472682579/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2995472149/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1777161859/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141488099732225580157/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70777596105937039319/2048000000000000000) := imul_nn (141488099732225580157/4096000000000000000) (70777596105937039319/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1639477/524288) (1648075/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6421/2048) (4299/524288) (by norm_num) hx12
  have hc12r : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9998943179/10000000000) := cos_encl2 _ (6421/2048) (isub (-5000159429/5000000000) (-9998943179/10000000000) (imul_py (-9999799103/10000000000) (-4999731467/5000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-103951/2000000000) (103951/2000000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817279/125000000) := sin_encl2 _ (6421/2048) (iadd (-9305177/5000000000) (1817279/125000000) (imul_nn (63384917/10000000000) (63387049/10000000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-81995271/10000000000) (81995271/10000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000159429/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9998943179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-9305177/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1817279/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2331746659/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2286598999/10000000000) := imul_px (-2331746659/10000000000) (-2286598999/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-173573/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (16949197/5000000000) := imul_px (-173573/400000000) (16949197/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-42974719/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (9304179/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (373891603/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (112131941/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146045651464449046461/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7305745254860239369/204800000000000000) := imul_nn (146045651464449046461/4096000000000000000) (7305745254860239369/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1111341/262144) (1115859/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (2175/512) (2259/262144) (by norm_num) hx13
  have hc13r : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4401130763/10000000000) := cos_encl2 _ (2175/512) (isub (-4555396237/10000000000) (-4401130763/10000000000) (imul_py (-4478346641/10000000000) (-4478180359/10000000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-19262399/2500000000) (19262399/2500000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-556390011/625000000) := sin_encl2 _ (2175/512) (iadd (-8979755581/10000000000) (-556390011/625000000) (imul_py (-8941163871/10000000000) (-4470415943/5000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-3859171/1000000000) (3859171/1000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4555396237/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4401130763/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8979755581/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-556390011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-506751779/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-119969307/1250000000) := imul_px (-506751779/5000000000) (-119969307/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-49946337/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1941311253/10000000000) := imul_px (-49946337/250000000) (-1941311253/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-360812687/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-193417719/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (62079959/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1646910859/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1878316066136372081/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9396033739932107177/256000000000000000) := imul_nn (1878316066136372081/51200000000000000) (9396033739932107177/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2762961/524288) (2772271/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10811/2048) (4655/524288) (by norm_num) hx14
  have hc14r : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (170033239/312500000) := cos_encl2 _ (10811/2048) (isub (1322752537/2500000000) (170033239/312500000) (imul_nn (2682965571/5000000000) (2683071327/5000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-37460497/5000000000) (37460497/5000000000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4195149823/5000000000) := sin_encl2 _ (10811/2048) (iadd (-2121480269/2500000000) (-4195149823/5000000000) (imul_py (-4219138331/5000000000) (-421897203/500000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-23822207/5000000000) (23822207/5000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1322752537/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (170033239/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2121480269/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4195149823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1104141421/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1159110009/10000000000) := imul_nn (1104141421/10000000000) (1159110009/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1807756109/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-218863627/1250000000) := imul_px (-1807756109/10000000000) (-218863627/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-339109327/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (385439133/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-162895353/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-103998157/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154193670400505269469/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301302319836014497/8000000000000000) := imul_nn (154193670400505269469/4096000000000000000) (301302319836014497/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3265641/524288) (3275159/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12775/2048) (4759/524288) (by norm_num) hx15
  have hc15r : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1249227291/1250000000) := cos_encl2 _ (12775/2048) (isub (9985169023/10000000000) (1249227291/1250000000) (imul_nn (312165247/312500000) (9989699447/10000000000) pt61.1 hd15.1 (by norm_num)) (imul_nx (-4118881/10000000000) (4118881/10000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-363071601/10000000000) := sin_encl2 _ (12775/2048) (iadd (-272222371/5000000000) (-363071601/10000000000) (imul_py (-453767519/10000000000) (-56718603/1250000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-90677223/10000000000) (90677223/10000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9985169023/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1249227291/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-272222371/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-363071601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2000096391/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1022317461/5000000000) := imul_nn (2000096391/10000000000) (1022317461/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-11138793/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-72725679/10000000000) := imul_px (-11138793/1000000000) (-72725679/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (207623383/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (486014811/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-185172939/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-44180959/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78934214627778712319/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19742911143895293627/512000000000000000) := imul_nn (78934214627778712319/2048000000000000000) (19742911143895293627/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (883773/1048576) (903107/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1745/2048) (9667/1048576) (by norm_num) hx16
  have hc16r : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6653796923/10000000000) := cos_encl2 _ (1745/2048) (isub (6514744209/10000000000) (6653796923/10000000000) (imul_nn (3292065329/5000000000) (3292205237/5000000000) pt62.1 hd16.1 (by norm_num)) (imul_px (-69386449/10000000000) (69386449/10000000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1896756463/2500000000) := sin_encl2 _ (1745/2048) (iadd (3732650207/5000000000) (1896756463/2500000000) (imul_nn (7526003211/10000000000) (1505264611/2000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-60702797/10000000000) (60702797/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6514744209/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6653796923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3732650207/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1896756463/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1255887653/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1310783101/10000000000) := imul_nn (1255887653/10000000000) (1310783101/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1439132269/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (186828389/1250000000) := imul_nn (1439132269/10000000000) (186828389/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (2916874717/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (935214289/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (256633787/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (329475819/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40330083649290840041/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80698415678778692613/2048000000000000000) := imul_nn (40330083649290840041/1024000000000000000) (80698415678778692613/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1767617/1048576) (1787711/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (217/128) (10047/1048576) (by norm_num) hx17
  have hc17r : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146815817/10000000000) := cos_encl2 _ (217/128) (isub (-41781891/312500000) (-1146815817/10000000000) (imul_py (-124194667/1000000000) (-1241889659/10000000000) pt63.1 hd17.1 (by norm_num)) (imul_px (-47536921/5000000000) (47536921/5000000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1986895703/2000000000) := sin_encl2 _ (217/128) (iadd (9910223447/10000000000) (1986895703/2000000000) (imul_nn (9922123241/10000000000) (9922578721/10000000000) pt63.2 hd17.1 (by norm_num)) (imul_nx (-5949897/5000000000) (5949897/5000000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41781891/312500000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1146815817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9910223447/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1986895703/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-254198061/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-21326241/1000000000) := imul_px (-254198061/10000000000) (-21326241/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (921454913/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (377754141/2000000000) := imul_nn (921454913/5000000000) (377754141/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (166417291/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1763797373/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (11780887/50000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3206673981/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-14606447/100000000) (-1081712391/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (32753511957/10000000000) (1783900293/400000000) hT hI17 (by norm_num)
  have e3 := icmul (-4321367037/10000000000) (-362546097/1000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1348575011/500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (9972583491/2500000000) := iadd (1348575011/500000000) (9972583491/2500000000) (iadd (31292867257/10000000000) (21757897467/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37014195829/10000000000) (12265195453/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-663881723/5000000000) (-239299267/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (15664733521/5000000000) (6421820397/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (183196591/312500000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2382384777/1250000000) := isub (183196591/312500000) (2382384777/1250000000) (isub (37971392897/10000000000) (25194272629/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (43318927/5000000000) (21050777/2000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (5123703251/2000000000) (26268484371/10000000000) hT hi17 (by norm_num)
  have hY := iadd (25705154109/10000000000) (1648358641/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3535314147/10000000000) (-1482293501/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-782069121/10000000000) (-187170529/2500000000) hM hi17 (by norm_num)
  have hYI := isub (-2786632031/10000000000) (-2182517881/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-387340763569/2000000000) (-120924536921/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (5973138809/2500000000) (26076965333/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1650474123/400000000) (49230635523/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (4403182481/10000000000) (246267041/500000000) hwi hi17 (by norm_num)
  have hZ := iadd (11416258889/2500000000) (54155976343/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-662871403/10000000000) (-509538391/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-365798943541/10000000000) (-356564827673/10000000000) hw hi17 (by norm_num)
  have hZI := isub (35590195627/1000000000) (7305788103/200000000) g3 g4 (by norm_num)
  have hPR2 : (2801695861/2000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (27303227383/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2174541821/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (22243028571/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2801695861/2000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2174541821/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (75/128) (19/32) (28483/2048) (3189731/16777216) (2801695861/2000000000) (2174541821/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp65 rp66 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt64.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt64.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt64.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt64.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6543689603/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6501221927/10000000000) := imul_px (-6543689603/10000000000) (-6501221927/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1463417573/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1423400203/10000000000) := imul_px (-1463417573/10000000000) (-1423400203/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3456310397/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3498778073/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1463417573/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1423400203/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp68 rp69 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4834846809/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2388613947/5000000000) := imul_px (-4834846809/10000000000) (-2388613947/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2149457459/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (220421873/1000000000) := imul_nn (2149457459/10000000000) (220421873/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-344634103/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1278449821/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (343019943/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (780818527/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt70.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt70.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt70.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt70.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (125503549/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (509715797/1250000000) := imul_nn (125503549/312500000) (509715797/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1851642029/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (29846813/156250000) := imul_nn (1851642029/10000000000) (29846813/156250000) hp4 hs4 (by norm_num)
  have hS4 : (659394289/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (559855311/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (507536383/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2691014559/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp74 rp75 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt73.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt73.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt73.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt73.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-91099169/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-223859953/625000000) := imul_px (-91099169/250000000) (-223859953/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-193544987/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-930911/6250000) := imul_px (-193544987/1250000000) (-930911/6250000) hp5 hs5 (by norm_num)
  have hS5 : (-251597401/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-782482693/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (989322019/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1201556959/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp77 rp78 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt76.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt76.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt76.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt76.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (342043229/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3477432403/10000000000) := imul_nn (342043229/1000000000) (3477432403/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-375950433/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-21893619/312500000) := imul_px (-375950433/5000000000) (-21893619/312500000) hp6 hs6 (by norm_num)
  have hS6 : (1207021343/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (269494971/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (237421153/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (500961151/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp80 rp81 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt79.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-236507801/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-140663147/1250000000) := imul_px (-236507801/2000000000) (-140663147/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (595591589/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (151948691/500000000) := imul_nn (595591589/2000000000) (151948691/500000000) hp7 hs7 (by norm_num)
  have hS7 : (1231503681/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (784822267/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1607689549/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3539934971/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp83 rp84 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt82.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2399960921/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1168224417/5000000000) := imul_px (-2399960921/10000000000) (-1168224417/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-921040347/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1779947189/10000000000) := imul_px (-921040347/5000000000) (-1779947189/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-29211431/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-7668043/100000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (343324601/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (879993891/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp86 rp87 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (902841847/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (373708867/2000000000) := imul_nn (902841847/5000000000) (373708867/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2123264199/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2059833441/10000000000) := imul_px (-2123264199/10000000000) (-2059833441/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (318613227/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (220348007/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-149993159/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-299845659/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp89 rp90 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt88.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt88.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt88.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt88.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (210718497/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (433808749/2000000000) := imul_nn (210718497/1000000000) (433808749/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1481041351/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1541284227/10000000000) := imul_nn (1481041351/10000000000) (1541284227/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (85762857/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (163539189/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (182768889/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (155179821/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp92 rp93 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt91.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt91.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt91.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt91.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-924329399/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-870127033/10000000000) := imul_px (-924329399/10000000000) (-870127033/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (142486019/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1168810813/5000000000) := imul_nn (142486019/625000000) (1168810813/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (72803281/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2400656747/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (150542593/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1789530097/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt94.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt94.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt94.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt94.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-475492041/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1165631349/5000000000) := imul_px (-475492041/2000000000) (-1165631349/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (-2219939/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-4312189/10000000000) := imul_px (-2219939/500000000) (-4312189/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-27868909/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (69394049/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (74161327/250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (714949601/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp98 rp99 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt97.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt97.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt97.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt97.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-999058453/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-945168447/10000000000) := imul_px (-999058453/10000000000) (-945168447/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1027467251/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-399553293/2000000000) := imul_px (-1027467251/5000000000) (-399553293/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1556436633/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-437887199/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (455759289/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (78849077/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp101 rp102 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt100.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt100.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt100.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt100.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (289486973/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (48567447/400000000) := imul_nn (289486973/2500000000) (48567447/400000000) hp14 hc14 (by norm_num)
  have hi14 : (-1825429099/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-13807557/78125000) := imul_px (-1825429099/10000000000) (-13807557/78125000) hp14 hs14 (by norm_num)
  have hS14 : (-398488741/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (338411777/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-913910521/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-47596439/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp104 rp105 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt103.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt103.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt103.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt103.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2044546947/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2089378979/10000000000) := imul_nn (2044546947/10000000000) (2089378979/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-75893819/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-18745487/5000000000) := imul_px (-75893819/10000000000) (-18745487/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (823029103/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (606947689/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-49490217/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-22787673/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt106.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt106.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt106.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt106.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (313810179/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (262314043/2000000000) := imul_nn (313810179/2500000000) (262314043/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1494544363/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (775797321/5000000000) := imul_nn (1494544363/10000000000) (775797321/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1450649461/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3739360971/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (504740023/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (165464739/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp110 rp111 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt109.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt109.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt109.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt109.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-295351589/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-253268049/10000000000) := imul_px (-295351589/10000000000) (-253268049/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (18791509/100000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (240817699/1250000000) := imul_nn (18791509/100000000) (240817699/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2605947333/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1743046461/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2383890923/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (203141219/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp113 rp114 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8236547879891357029/204800000000000000) := imul_nn (10290807347516208149/256000000000000000) (8236547879891357029/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310281/524288) (1320375/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2569/1024) (5047/524288) (by norm_num) hx18
  have hc18r : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80064213/100000000) := cos_encl2 _ (2569/1024) (isub (-4060328677/5000000000) (-80064213/100000000) (imul_py (-8063726139/10000000000) (-1612670503/2000000000) pt112.1 hd18.1 (by norm_num)) (imul_px (-11386243/2000000000) (11386243/2000000000) pt112.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1198340549/2000000000) := sin_encl2 _ (2569/1024) (iadd (5836179601/10000000000) (1198340549/2000000000) (imul_nn (2956902081/5000000000) (739259773/1250000000) pt112.2 hd18.1 (by norm_num)) (imul_nx (-77624561/10000000000) (77624561/10000000000) pt112.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-80064213/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1198340549/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-763584627/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1472064469/10000000000) := imul_px (-763584627/5000000000) (-1472064469/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1073042787/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1126798461/10000000000) := imul_nn (1073042787/10000000000) (1126798461/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1078778079/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2014028453/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (345693371/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (875411593/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp116 rp117 h1 h2
  have hx19r : (83866455443570908017/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20976551342460497581/512000000000000000) := imul_nn (83866455443570908017/2048000000000000000) (20976551342460497581/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (852309/262144) (857515/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (6679/2048) (2603/262144) (by norm_num) hx19
  have hc19r : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916178513/10000000000) := cos_encl2 _ (6679/2048) (isub (-9940370593/10000000000) (-9916178513/10000000000) (imul_py (-9928519287/10000000000) (-9928029819/10000000000) pt115.1 hd19.1 (by norm_num)) (imul_nx (-5925653/5000000000) (5925653/5000000000) pt115.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1094880561/10000000000) := sin_encl2 _ (6679/2048) (iadd (-161514123/1250000000) (-1094880561/10000000000) (imul_py (-1193526193/10000000000) (-149183419/1250000000) pt115.2 hd19.1 (by norm_num)) (imul_nx (-98586791/10000000000) (98586791/10000000000) pt115.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9940370593/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9916178513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-161514123/1250000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1094880561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-905927773/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1766339629/10000000000) := imul_px (-905927773/5000000000) (-1766339629/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-235516579/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-48756961/2500000000) := imul_px (-235516579/10000000000) (-48756961/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-733077467/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (30961103/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3221417131/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4182030121/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-104493723/10000000000) (309267057/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (896051017/200000000) (14547512371/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-17212627687/5000000000) (-33560452951/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (10272801753/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (2493886359/1000000000) := iadd (10272801753/10000000000) (2493886359/1000000000) (iadd (44698057127/10000000000) (58499316541/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2550066167/2500000000) (3446418249/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-882146979/5000000000) (-133386803/1000000000) hM hI19 (by norm_num)
  have f3 := icmul (-4474815001/10000000000) (-926382259/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-2580433801/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1210690901/1250000000) := isub (-2580433801/5000000000) (1210690901/1250000000) (isub (-4433198319/5000000000) (5210712207/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (365687501/5000000000) (764376559/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-32770499/100000000) (-67809791/250000000) hT hi19 (by norm_num)
  have hY := iadd (-1272837449/5000000000) (-1948015081/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3151339207/1250000000) (-24565747877/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (20188429/2500000000) (99358557/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-25310072213/10000000000) (-24646501593/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1938551216723/10000000000) (-968319560289/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21730804443/10000000000) (23915214539/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (171038121287/5000000000) (351237477323/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-70405369/1250000000) (-423811193/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (170756499811/5000000000) (35081366613/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-433309141/1000000000) (-767679621/2000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (37769855229/10000000000) (22828047539/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-6248648311/1250000000) (-20804126667/5000000000) g3 g4 (by norm_num)
  have hPR2 : (6372336663/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (2775035747/1000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (867891547/1250000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (346219859/156250000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6372336663/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (867891547/1250000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (37/64) (75/128) (56993/4096) (382253/2097152) (6372336663/5000000000) (867891547/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp65 rp66 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt118.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt118.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt118.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt118.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3268539839/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1623755449/2500000000) := imul_px (-3268539839/5000000000) (-1623755449/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1490988127/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-726561071/5000000000) := imul_px (-1490988127/10000000000) (-726561071/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1731460161/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (876244551/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1490988127/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-726561071/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp68 rp69 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt119.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt119.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt119.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt119.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-970083903/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1198320513/2500000000) := imul_px (-970083903/2000000000) (-1198320513/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2114685961/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1084235713/5000000000) := imul_nn (2114685961/10000000000) (1084235713/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1387499193/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-161037981/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (311848917/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (178837321/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt120.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt120.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt120.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt120.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1999339393/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2029958507/5000000000) := imul_nn (1999339393/5000000000) (2029958507/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (236192943/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (973607131/5000000000) := imul_nn (236192943/1250000000) (973607131/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2611179593/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1385806583/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1256620689/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1331281773/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp74 rp75 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt121.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt121.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt121.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt121.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-7256493/20000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1782977913/5000000000) := imul_px (-7256493/20000000) (-1782977913/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-792662597/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-190802449/1250000000) := imul_px (-792662597/5000000000) (-190802449/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1017066907/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-39717133/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (115989523/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (568071977/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp77 rp78 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt122.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt122.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt122.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt122.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1714447981/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3485509563/10000000000) := imul_nn (1714447981/5000000000) (3485509563/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-88893923/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-660413841/10000000000) := imul_px (-88893923/1250000000) (-660413841/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (482365811/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2691166903/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (67739/3125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (475730113/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp80 rp81 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt123.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt123.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt123.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt123.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-122043183/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-581801621/5000000000) := imul_px (-122043183/1000000000) (-581801621/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2963090717/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (47251031/156250000) := imul_nn (2963090717/10000000000) (47251031/156250000) hp7 hs7 (by norm_num)
  have hS7 : (47655889/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1527563661/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3179855517/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3499796097/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp83 rp84 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt124.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt124.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt124.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt124.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2374937427/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-144469879/625000000) := imul_px (-2374937427/10000000000) (-144469879/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-1874291799/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-181214471/1000000000) := imul_px (-1874291799/10000000000) (-181214471/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-591770101/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-783954403/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (652781859/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1687651387/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp86 rp87 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt125.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt125.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt125.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt125.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (458834487/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (9488717/50000000) := imul_nn (458834487/2500000000) (9488717/50000000) hp9 hc9 (by norm_num)
  have hi9 : (-2096781467/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-406775237/2000000000) := imul_px (-2096781467/10000000000) (-406775237/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (325898873/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1113788997/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-791217749/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-173112399/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp89 rp90 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt126.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt126.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt126.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt126.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2083966239/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2146035729/10000000000) := imul_nn (2083966239/10000000000) (2146035729/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1513027889/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (393417951/2500000000) := imul_nn (1513027889/10000000000) (393417951/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (547152797/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1629912363/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (36090507/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (613723503/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp92 rp93 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt127.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt127.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt127.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt127.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-960091803/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-113284849/1250000000) := imul_px (-960091803/10000000000) (-113284849/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (453099047/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (580828221/2500000000) := imul_nn (453099047/2000000000) (580828221/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (887836091/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1176772967/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (23898443/80000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (355075989/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt128.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt128.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt128.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt128.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-594267533/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2330272109/10000000000) := imul_px (-594267533/2500000000) (-2330272109/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-16458453/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-42274319/10000000000) := imul_px (-16458453/2000000000) (-42274319/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-12027959/200000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (930953/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (290501311/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3508485571/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp98 rp99 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt129.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt129.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt129.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt129.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-48222809/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-910241807/10000000000) := imul_px (-48222809/500000000) (-910241807/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-414257279/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-503509043/2500000000) := imul_px (-414257279/2000000000) (-503509043/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-156585413/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-443483991/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (166745343/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1494449399/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp101 rp102 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt130.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt130.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt130.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt130.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (297335553/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1245567051/10000000000) := imul_nn (297335553/2500000000) (1245567051/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-902134517/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-109142969/625000000) := imul_px (-902134517/5000000000) (-109142969/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-188255959/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (358599069/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-970542319/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-50367621/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp104 rp105 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt131.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt131.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt131.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt131.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (7990359/39062500) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2089732067/10000000000) := imul_nn (7990359/39062500) (2089732067/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-7891531/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-78311/625000000) := imul_px (-7891531/2000000000) (-78311/625000000) hp15 hs15 (by norm_num)
  have hS15 : (834509993/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (19127587/78125000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-504999987/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-253091081/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp107 rp108 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt132.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt132.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt132.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt132.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1227913129/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1283454151/10000000000) := imul_nn (1227913129/10000000000) (1283454151/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1517734947/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (24597871/156250000) := imul_nn (1517734947/10000000000) (24597871/156250000) hp16 hs16 (by norm_num)
  have hS16 : (579386623/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3731785287/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (507734973/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1321172663/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp110 rp111 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt133.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt133.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt133.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt133.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-330735551/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-288392577/10000000000) := imul_px (-330735551/10000000000) (-288392577/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (936751793/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (960685459/5000000000) := imul_nn (936751793/5000000000) (960685459/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (641549391/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (344339271/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2381238559/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3242543581/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp113 rp114 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt134.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt134.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt134.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt134.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1547803033/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-373190887/2500000000) := imul_px (-1547803033/10000000000) (-373190887/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (52220219/500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (274484121/2500000000) := imul_nn (52220219/500000000) (274484121/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (1018394531/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (975314581/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3425642939/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (868096013/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp116 rp117 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt135.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt135.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt135.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt135.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1807708939/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-176165551/1000000000) := imul_px (-1807708939/10000000000) (-176165551/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-67441309/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-22883187/1000000000) := imul_px (-67441309/2500000000) (-22883187/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-98664301/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (47243413/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3155877703/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (822329639/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-3986163/500000000) (20812001/625000000) hM hS19 (by norm_num)
  have e2 := imul_nn (43911850079/10000000000) (28618918467/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-34346469841/10000000000) (-3347145469/1000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (4742828489/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (1204968713/500000000) := iadd (4742828489/5000000000) (1204968713/500000000) (iadd (43832126819/10000000000) (1151416579/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1098796571/1000000000) (2630683017/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1734601583/10000000000) (-1306730611/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-1281384871/2500000000) (-434780553/1000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-5333429569/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2372706021/2500000000) := isub (-5333429569/10000000000) (2372706021/2500000000) (isub (-9681235099/10000000000) (21826423/50000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (182358871/2500000000) (762627209/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-3755374453/10000000000) (-398004601/1250000000) hT hi19 (by norm_num)
  have hY := iadd (-3025938969/10000000000) (-2421409599/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5032986509/2000000000) (-24512214961/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (11843837/1250000000) (113807209/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-12639369877/5000000000) (-24606965657/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1940386056901/10000000000) (-1938473091721/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (173928833/80000000) (2392654419/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (341492180301/10000000000) (175382661009/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-129090997/2000000000) (-497505751/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (85211681329/2500000000) (350267816267/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2162611391/5000000000) (-3830033587/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (11089610563/2500000000) (26172435129/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-708376163/125000000) (-48188475839/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6095651777/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (13574303049/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6721500219/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (21918840997/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6095651777/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6721500219/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (37/64) (75/128) (14255/1024) (382253/2097152) (6095651777/5000000000) (6721500219/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28483/2048) ≤ t) (h4 : t ≤ (56993/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28483/2048) ≤ t ∧ t ≤ (56993/4096) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9871455571931197881/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19752268630851806081/2048000000000000000) := imul_nn (9871455571931197881/1024000000000000000) (19752268630851806081/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (879993/262144) (881287/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (215/64) (647/262144) (by norm_num) hx2
  have hc2r : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2439606903/2500000000) := cos_encl2 _ (215/64) (isub (-2442280697/2500000000) (-2439606903/2500000000) (imul_py (-976379007/1000000000) (-976376033/1000000000) pt64.1 hd2.1 (by norm_num)) (imul_nx (-2666359/5000000000) (2666359/5000000000) pt64.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133534011/625000000) := sin_encl2 _ (215/64) (iadd (-1092373479/5000000000) (-133534011/625000000) (imul_py (-1080324429/5000000000) (-540160569/2500000000) pt64.2 hd2.1 (by norm_num)) (imul_nx (-240981/100000000) (240981/100000000) pt64.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2442280697/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2439606903/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1092373479/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133534011/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3254175069/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6466111351/10000000000) := imul_px (-3254175069/5000000000) (-6466111351/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-727757163/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1415712971/10000000000) := imul_px (-727757163/5000000000) (-1415712971/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1745824931/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3533888649/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-727757163/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1415712971/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15645886909053615487/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62613210168112260007/4096000000000000000) := imul_nn (15645886909053615487/1024000000000000000) (62613210168112260007/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1422161/524288) (1426095/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5563/2048) (1967/524288) (by norm_num) hx3
  have hc3r : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28417727/31250000) := cos_encl2 _ (5563/2048) (isub (-9124694699/10000000000) (-28417727/31250000) (imul_py (-364368629/400000000) (-4554575807/5000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-7739487/5000000000) (7739487/5000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4159971091/10000000000) := sin_encl2 _ (5563/2048) (iadd (818318193/2000000000) (4159971091/10000000000) (imul_nn (4125766509/10000000000) (4125795547/10000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-4271943/1250000000) (4271943/1250000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-9124694699/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-28417727/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (818318193/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4159971091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4793527599/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-947280187/2000000000) := imul_px (-4793527599/10000000000) (-947280187/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (42621757/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2185381199/10000000000) := imul_nn (42621757/200000000) (2185381199/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1301877737/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-601256143/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (168893381/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (192417057/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19742911143875640357/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3950453726167830727/204800000000000000) := imul_nn (19742911143875640357/1024000000000000000) (3950453726167830727/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (28203/65536) (28821/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (891/2048) (309/65536) (by norm_num) hx4
  have hc4r : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (181766507/200000000) := cos_encl2 _ (891/2048) (isub (361939233/400000000) (181766507/200000000) (imul_nn (9068352687/10000000000) (566778343/625000000) pt70.1 hd4.1 (by norm_num)) (imul_px (-9935931/5000000000) (9935931/5000000000) pt70.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (170295713/400000000) := sin_encl2 _ (891/2048) (iadd (2085915539/5000000000) (170295713/400000000) (imul_nn (4214588527/10000000000) (263414711/625000000) pt70.2 hd4.1 (by norm_num)) (imul_px (-42757449/10000000000) (42757449/10000000000) pt70.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (361939233/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (181766507/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2085915539/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (170295713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3972852171/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4033801029/10000000000) := imul_nn (3972852171/10000000000) (4033801029/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1831696223/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1889619363/10000000000) := imul_nn (1831696223/10000000000) (1889619363/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1335487217/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2831288743/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2507269747/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2659287591/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45841620059833895661/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9172669494340738507/409600000000000000) := imul_nn (45841620059833895661/2048000000000000000) (9172669494340738507/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3705715/1048576) (3717261/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7249/2048) (5773/1048576) (by norm_num) hx5
  have hc5r : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839413273/2000000000) := cos_encl2 _ (7249/2048) (isub (-9239878241/10000000000) (-1839413273/2000000000) (imul_py (-115231777/125000000) (-4609201223/5000000000) pt73.1 hd5.1 (by norm_num)) (imul_nx (-21336081/10000000000) (21336081/10000000000) pt73.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-95613911/250000000) := sin_encl2 _ (7249/2048) (iadd (-3926121683/10000000000) (-95613911/250000000) (imul_py (-3875368429/10000000000) (-1937654847/5000000000) pt73.2 hd5.1 (by norm_num)) (imul_nx (-25376627/5000000000) (25376627/5000000000) pt73.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9239878241/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1839413273/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3926121683/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-95613911/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3598434909/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-353700519/1000000000) := imul_px (-3598434909/10000000000) (-353700519/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1529012933/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1470846837/10000000000) := imul_px (-1529012933/10000000000) (-1470846837/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-37098419/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-705716447/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (489128407/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (594220377/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (51034684961996087443/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20423549485953052477/819200000000000000) := imul_nn (51034684961996087443/2048000000000000000) (20423549485953052477/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1591141/262144) (1594267/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12443/2048) (1563/262144) (by norm_num) hx6
  have hc6r : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4898884989/5000000000) := cos_encl2 _ (12443/2048) (isub (1221628647/1250000000) (4898884989/5000000000) (imul_nn (305791019/312500000) (4892743273/5000000000) pt76.1 hd6.1 (by norm_num)) (imul_nx (-1535429/1250000000) (1535429/1250000000) pt76.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2001777173/10000000000) := sin_encl2 _ (12443/2048) (iadd (-1059251607/5000000000) (-2001777173/10000000000) (imul_py (-257519813/1250000000) (-2060121883/10000000000) pt76.2 hd6.1 (by norm_num)) (imul_px (-5834471/1000000000) (5834471/1000000000) pt76.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1221628647/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4898884989/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1059251607/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2001777173/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1686443297/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (428636771/1250000000) := imul_nn (1686443297/5000000000) (428636771/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-741449027/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-690857181/10000000000) := imul_px (-741449027/10000000000) (-690857181/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2445426119/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2723377721/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (236807787/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (497583573/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55425358775515877057/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27725814281290058643/1024000000000000000) := imul_nn (55425358775515877057/2048000000000000000) (27725814281290058643/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2024191/1048576) (2038017/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3967/2048) (6913/1048576) (by norm_num) hx7
  have hc7r : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3519209947/10000000000) := cos_encl2 _ (3967/2048) (isub (-1821199687/5000000000) (-3519209947/10000000000) (imul_py (-3580843571/10000000000) (-14323063/40000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-61555803/10000000000) (61555803/10000000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (936049999/1000000000) := sin_encl2 _ (3967/2048) (iadd (9313081859/10000000000) (936049999/1000000000) (imul_nn (2334172367/2500000000) (9336892381/10000000000) pt79.2 hd7.1 (by norm_num)) (imul_nx (-23607609/10000000000) (23607609/10000000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1821199687/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3519209947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9313081859/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (936049999/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-232939481/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1108327309/10000000000) := imul_px (-232939481/2000000000) (-1108327309/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (733257117/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (374140399/1250000000) := imul_nn (733257117/2500000000) (374140399/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (640364357/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (403762603/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (633967251/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (698141353/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59228733431640137183/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118513611785009673911/4096000000000000000) := imul_nn (59228733431640137183/2048000000000000000) (118513611785009673911/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3971519/1048576) (3985985/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7771/2048) (7233/1048576) (by norm_num) hx8
  have hc8r : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1975380691/2500000000) := cos_encl2 _ (7771/2048) (isub (-159710281/200000000) (-1975380691/2500000000) (imul_py (-79436129/100000000) (-3971711957/5000000000) pt82.1 hd8.1 (by norm_num)) (imul_nx (-838023/200000000) (838023/200000000) pt82.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-188109903/312500000) := sin_encl2 _ (7771/2048) (iadd (-6129250327/10000000000) (-188109903/312500000) (imul_py (-607445587/1000000000) (-6074311353/10000000000) pt82.2 hd8.1 (by norm_num)) (imul_nx (-54794457/10000000000) (54794457/10000000000) pt82.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-159710281/200000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1975380691/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6129250327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-188109903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-36895111/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1149399141/5000000000) := imul_px (-36895111/156250000) (-1149399141/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-362479351/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1751264347/10000000000) := imul_px (-362479351/2000000000) (-1751264347/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-108055839/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-68374787/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2714879/20000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (869721209/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15645886909060223543/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125226420336173967223/4096000000000000000) := imul_nn (15645886909060223543/512000000000000000) (125226420336173967223/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (177787/32768) (178277/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (11127/2048) (245/32768) (by norm_num) hx9
  have hc9r : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6655407351/10000000000) := cos_encl2 _ (11127/2048) (isub (3271435723/5000000000) (6655407351/10000000000) (imul_nn (6599047169/10000000000) (1649807907/2500000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-56175723/10000000000) (56175723/10000000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-93297247/125000000) := sin_encl2 _ (11127/2048) (iadd (-7562672127/10000000000) (-93297247/125000000) (imul_py (-1878332737/2500000000) (-7513120939/10000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-49341179/10000000000) (49341179/10000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3271435723/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6655407351/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7562672127/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-93297247/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (887476027/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (459185757/2500000000) := imul_nn (887476027/5000000000) (459185757/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-104356387/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-253097041/1250000000) := imul_px (-104356387/500000000) (-253097041/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (10849901/156250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (576497579/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9121103/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-28533391/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6558453120372275213/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65615616102530250717/2048000000000000000) := imul_nn (6558453120372275213/204800000000000000) (65615616102530250717/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (19907/32768) (20413/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (315/512) (253/32768) (by norm_num) hx10
  have hc10r : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4105471721/5000000000) := cos_encl2 _ (315/512) (isub (8121577143/10000000000) (4105471721/5000000000) (imul_nn (4083069293/5000000000) (8166381999/10000000000) pt88.1 hd10.1 (by norm_num)) (imul_px (-44561443/10000000000) (44561443/10000000000) pt88.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5834551583/10000000000) := sin_encl2 _ (315/512) (iadd (5708275143/10000000000) (5834551583/10000000000) (imul_nn (1442831837/2500000000) (2885749689/5000000000) pt88.2 hd10.1 (by norm_num)) (imul_px (-12610441/2000000000) (12610441/2000000000) pt88.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8121577143/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4105471721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5708275143/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5834551583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2069617653/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (532593491/2500000000) := imul_nn (2069617653/10000000000) (532593491/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (181829631/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1513806163/10000000000) := imul_nn (181829631/1250000000) (1513806163/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2764011317/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1641684561/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (90618601/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1228472253/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34149625527544656311/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136663245282648396159/4096000000000000000) := imul_nn (34149625527544656311/1024000000000000000) (136663245282648396159/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1013613/524288) (1022099/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (497/256) (4243/524288) (by norm_num) hx11
  have hc11r : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-221642953/625000000) := cos_encl2 _ (497/256) (isub (-3697274401/10000000000) (-221642953/625000000) (imul_py (-14147813/39062500) (-3621721521/10000000000) pt91.1 hd11.1 (by norm_num)) (imul_px (-75434273/10000000000) (75434273/10000000000) pt91.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1870075453/2000000000) := sin_encl2 _ (497/256) (iadd (1858289957/2000000000) (1870075453/2000000000) (imul_nn (1165095113/1250000000) (4660533073/5000000000) pt91.2 hd11.1 (by norm_num)) (imul_nx (-29311119/10000000000) (29311119/10000000000) pt91.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3697274401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-221642953/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1858289957/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1870075453/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-907174769/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-42698909/500000000) := imul_px (-907174769/10000000000) (-42698909/500000000) hp11 hc11 (by norm_num)
  have hi11 : (1118732751/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (286779713/1250000000) := imul_nn (1118732751/5000000000) (286779713/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (464209137/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1214695471/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (296241431/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3522709957/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70777596105884915429/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141622284691418378749/4096000000000000000) := imul_nn (70777596105884915429/2048000000000000000) (141622284691418378749/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1648069/524288) (1656891/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6455/2048) (4411/524288) (by norm_num) hx12
  have hc12r : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-624891003/625000000) := cos_encl2 _ (6455/2048) (isub (-5000168403/5000000000) (-624891003/625000000) (imul_py (-4999736689/5000000000) (-2499779869/2500000000) pt94.1 hd12.1 (by norm_num)) (imul_nx (-215857/2500000000) (215857/2500000000) pt94.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18493999/10000000000) := sin_encl2 _ (6455/2048) (iadd (-186755069/10000000000) (-18493999/10000000000) (imul_py (-102626351/10000000000) (-102622717/10000000000) pt94.2 hd12.1 (by norm_num)) (imul_nx (-42064359/5000000000) (42064359/5000000000) pt94.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-5000168403/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-624891003/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-186755069/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-18493999/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2331750843/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2286441863/10000000000) := imul_px (-2331750843/10000000000) (-2286441863/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-43545163/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-2114641/5000000000) := imul_px (-43545163/10000000000) (-2114641/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-94982859/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (142949079/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2918869147/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (140739227/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (73057452548550241317/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14618415872985627299/409600000000000000) := imul_nn (73057452548550241317/2048000000000000000) (14618415872985627299/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4463425/1048576) (4481215/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8735/2048) (8895/1048576) (by norm_num) hx13
  have hc13r : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1062063997/2500000000) := cos_encl2 _ (8735/2048) (isub (-1100345611/2500000000) (-1062063997/2500000000) (imul_py (-2162448511/5000000000) (-432474141/1000000000) pt97.1 hd13.1 (by norm_num)) (imul_nx (-38242711/5000000000) (38242711/5000000000) pt97.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2244844127/2500000000) := sin_encl2 _ (8735/2048) (iadd (-141454321/156250000) (-2244844127/2500000000) (imul_py (-2254097183/2500000000) (-28175201/31250000) pt97.2 hd13.1 (by norm_num)) (imul_nx (-9171953/2500000000) (9171953/2500000000) pt97.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1100345611/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1062063997/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-141454321/156250000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2244844127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-979237927/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-463208529/5000000000) := imul_px (-979237927/10000000000) (-463208529/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1007083117/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1958132371/10000000000) := imul_px (-1007083117/5000000000) (-1958132371/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-727076111/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-783467979/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (904702913/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (97521769/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (939603373992558457/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18800974298351668867/512000000000000000) := imul_nn (939603373992558457/25600000000000000) (18800974298351668867/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (346493/65536) (347651/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (5423/1024) (579/65536) (by norm_num) hx14
  have hc14r : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2791645307/5000000000) := cos_encl2 _ (5423/1024) (isub (2717808039/5000000000) (2791645307/5000000000) (imul_nn (2754672917/5000000000) (2754780429/5000000000) pt100.1 hd14.1 (by norm_num)) (imul_nx (-18432439/2500000000) (18432439/2500000000) pt100.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1037042573/1250000000) := sin_encl2 _ (5423/1024) (iadd (-8394018447/10000000000) (-1037042573/1250000000) (imul_py (-2086335591/2500000000) (-8345016667/10000000000) pt100.2 hd14.1 (by norm_num)) (imul_px (-48676083/10000000000) (48676083/10000000000) pt100.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2717808039/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2791645307/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8394018447/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1037042573/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1134318153/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (9515269/80000000) := imul_nn (1134318153/10000000000) (9515269/80000000) hp14 hc14 (by norm_num)
  have hi14 : (-223522261/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1731301401/10000000000) := imul_px (-223522261/1250000000) (-1731301401/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-319834069/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (202970323/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-35339007/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-170953097/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (77133393877967501893/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (602890254341676587/16000000000000000) := imul_nn (77133393877967501893/2048000000000000000) (602890254341676587/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6550307/1048576) (6569181/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3203/512) (9437/1048576) (by norm_num) hx15
  have hc15r : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (124984071/125000000) := cos_encl2 _ (3203/512) (isub (1998680577/2000000000) (124984071/125000000) (imul_nn (1999172373/2000000000) (99962667/100000000) pt103.1 hd15.1 (by norm_num)) (imul_nx (-122949/500000000) (122949/500000000) pt103.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-91624801/5000000000) := sin_encl2 _ (3203/512) (iadd (-363189963/10000000000) (-91624801/5000000000) (imul_py (-68306329/2500000000) (-273214249/10000000000) pt103.2 hd15.1 (by norm_num)) (imul_px (-89964647/10000000000) (89964647/10000000000) pt103.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1998680577/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (124984071/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-363189963/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-91624801/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2001745689/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2045638917/10000000000) := imul_nn (2001745689/10000000000) (2045638917/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-37152511/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-293649/80000000) := imul_px (-37152511/5000000000) (-293649/80000000) hp15 hs15 (by norm_num)
  have hS15 : (84095581/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2451579563/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-957780197/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-103829611/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39485822287764468343/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39504537261665711817/1024000000000000000) := imul_nn (39485822287764468343/1024000000000000000) (39504537261665711817/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (903093/1048576) (922699/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1783/2048) (9803/1048576) (by norm_num) hx16
  have hc16r : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6515129119/10000000000) := cos_encl2 _ (1783/2048) (isub (1592965581/2500000000) (6515129119/10000000000) (imul_nn (257734197/400000000) (3221818259/5000000000) pt106.1 hd16.1 (by norm_num)) (imul_px (-71492601/10000000000) (71492601/10000000000) pt106.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7707432909/10000000000) := sin_encl2 _ (1783/2048) (iadd (948327161/1250000000) (7707432909/10000000000) (imul_nn (1911714501/2500000000) (7647192193/10000000000) pt106.2 hd16.1 (by norm_num)) (imul_px (-15060179/2500000000) (15060179/2500000000) pt106.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1592965581/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6515129119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (948327161/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7707432909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (49133737/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (641732927/5000000000) := imul_nn (49133737/400000000) (641732927/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (58500771/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (189793379/1250000000) := imul_nn (58500771/400000000) (189793379/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (582051009/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3735045417/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (252369539/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (131068781/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20174603919681606577/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161473328117846927223/4096000000000000000) := imul_nn (20174603919681606577/512000000000000000) (161473328117846927223/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (27925/16384) (28235/16384) hx17r (by norm_num)
  have hd17 := dtrig _ (1755/1024) (155/16384) (by norm_num) hx17
  have hc17r : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-333032741/2500000000) := cos_encl2 _ (1755/1024) (isub (-759735287/5000000000) (-333032741/2500000000) (imul_py (-1425832673/10000000000) (-285153773/2000000000) pt109.1 hd17.1 (by norm_num)) (imul_px (-93637901/10000000000) (93637901/10000000000) pt109.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911317123/10000000000) := sin_encl2 _ (1755/1024) (iadd (9883896157/10000000000) (9911317123/10000000000) (imul_nn (395895407/400000000) (1979565621/2000000000) pt109.2 hd17.1 (by norm_num)) (imul_nx (-6744509/5000000000) (6744509/5000000000) pt109.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-759735287/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-333032741/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9883896157/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9911317123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-11555439/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-123861851/5000000000) := imul_px (-11555439/400000000) (-123861851/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (183801399/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1884367197/10000000000) := imul_nn (183801399/1000000000) (1884367197/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (262136907/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (697464343/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (585688267/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3195055007/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (10290807347516208149/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8236547879891357029/204800000000000000) := imul_nn (10290807347516208149/256000000000000000) (8236547879891357029/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1310281/524288) (1320375/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (2569/1024) (5047/524288) (by norm_num) hx18
  have hc18r : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80064213/100000000) := cos_encl2 _ (2569/1024) (isub (-4060328677/5000000000) (-80064213/100000000) (imul_py (-8063726139/10000000000) (-1612670503/2000000000) pt112.1 hd18.1 (by norm_num)) (imul_px (-11386243/2000000000) (11386243/2000000000) pt112.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1198340549/2000000000) := sin_encl2 _ (2569/1024) (iadd (5836179601/10000000000) (1198340549/2000000000) (imul_nn (2956902081/5000000000) (739259773/1250000000) pt112.2 hd18.1 (by norm_num)) (imul_nx (-77624561/10000000000) (77624561/10000000000) pt112.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-4060328677/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-80064213/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5836179601/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1198340549/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-746535193/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-719598213/5000000000) := imul_px (-746535193/5000000000) (-719598213/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (524542021/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (550819567/5000000000) := imul_nn (524542021/5000000000) (550819567/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (282074671/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2048125289/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (339183711/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4296694141/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-424025939/5000000000) (-22918567/500000000) hM hS18 (by norm_num)
  have e2 := imul_nn (23586351661/5000000000) (59785519819/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-6718816737/2500000000) (-6476383917/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (1215586531/625000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (33421612811/10000000000) := iadd (1215586531/625000000) (33421612811/10000000000) (iadd (11581162861/2500000000) (59327148479/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3138411271/2000000000) (2849824331/1000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-889549959/5000000000) (-55117353/400000000) hM hI18 (by norm_num)
  have f3 := icmul (4720878189/2500000000) (4957376103/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-344939279/1250000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (1424228809/1250000000) := isub (-344939279/1250000000) (1424228809/1250000000) (isub (853499509/500000000) (7569335807/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (146168387/2500000000) (618224457/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (14590361703/10000000000) (7664272359/5000000000) hT hi18 (by norm_num)
  have hY := iadd (15175035251/10000000000) (637870767/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20775039187/10000000000) (-2501991687/1250000000) hT hr18 (by norm_num)
  have v2 := imul_py (-228073727/5000000000) (-53273799/1250000000) hM hi18 (by norm_num)
  have hYI := isub (-4069769759/2000000000) (-9779893021/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-484634447247/2500000000) (-1936625692843/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (23903884887/10000000000) (3261165619/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (278718477563/10000000000) (36179667061/1250000000) hw hr18 (by norm_num)
  have g2 := imul_nn (2507718417/10000000000) (574820427/2000000000) hwi hi18 (by norm_num)
  have hZ := iadd (14061309799/500000000) (292311438623/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-486914981/1250000000) (-3440238569/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-213556909109/10000000000) (-25396038871/1250000000) hw hi18 (by norm_num)
  have hZI := isub (2490912389/125000000) (10505833527/500000000) g3 g4 (by norm_num)
  have hPR2 : (12777973037/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (6796847221/2500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7942938933/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (11270508617/5000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12777973037/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7942938933/10000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (75/128) (19/32) (56993/4096) (24099/131072) (12777973037/10000000000) (7942938933/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (56993/4096) ≤ t) (h4 : t ≤ (14255/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56993/4096) ≤ t ∧ t ≤ (14255/1024) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19752268630799942451/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (988081305889468867/102400000000000000) := imul_nn (19752268630799942451/2048000000000000000) (988081305889468867/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3524763/1048576) (3529573/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6889/2048) (2405/1048576) (by norm_num) hx2
  have hc2r : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4874560563/5000000000) := cos_encl2 _ (6889/2048) (isub (-4879627391/5000000000) (-4874560563/5000000000) (imul_py (-9754200783/10000000000) (-78033401/80000000) pt118.1 hd2.1 (by norm_num)) (imul_nx (-5053999/10000000000) (5053999/10000000000) pt118.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1090578617/5000000000) := sin_encl2 _ (6889/2048) (iadd (-2225907243/10000000000) (-1090578617/5000000000) (imul_py (-2203535137/10000000000) (-110176467/500000000) pt118.2 hd2.1 (by norm_num)) (imul_nx (-11186053/5000000000) (11186053/5000000000) pt118.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4879627391/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4874560563/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2225907243/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1090578617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6501775911/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-25234159/39062500) := imul_px (-6501775911/10000000000) (-25234159/39062500) hp2 hc2 (by norm_num)
  have hi2 : (-92683499/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1445274393/10000000000) := imul_px (-92683499/625000000) (-1445274393/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3498224089/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (13828341/39062500) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-92683499/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1445274393/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31306605084004237877/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3132143634995316149/204800000000000000) := imul_nn (31306605084004237877/2048000000000000000) (3132143634995316149/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (356511/131072) (357473/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2789/1024) (481/131072) (by norm_num) hx3
  have hc3r : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4562116233/5000000000) := cos_encl2 _ (2789/1024) (isub (-2288521177/2500000000) (-4562116233/5000000000) (imul_py (-9139189357/10000000000) (-9139127817/10000000000) pt119.1 hd3.1 (by norm_num)) (imul_px (-14895351/10000000000) (14895351/10000000000) pt119.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4092506031/10000000000) := sin_encl2 _ (2789/1024) (iadd (2012700911/5000000000) (4092506031/10000000000) (imul_nn (202947013/500000000) (4058967593/10000000000) pt119.2 hd3.1 (by norm_num)) (imul_nx (-16769219/5000000000) (16769219/5000000000) pt119.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2288521177/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4562116233/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2012700911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4092506031/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4808967219/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1188079473/2500000000) := imul_px (-4808967219/10000000000) (-1188079473/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1048306757/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (537484849/2500000000) := imul_nn (1048306757/5000000000) (537484849/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-131074313/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-303065649/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (61367753/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (704665003/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39504537261626386647/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (197616261177767189/10240000000000000) := imul_nn (39504537261626386647/2048000000000000000) (197616261177767189/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (230561/524288) (235359/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (455/1024) (2399/524288) (by norm_num) hx4
  have hc4r : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (904863233/1000000000) := cos_encl2 _ (455/1024) (isub (9009199493/10000000000) (904863233/1000000000) (imul_nn (180577373/200000000) (9028963173/10000000000) pt120.1 hd4.1 (by norm_num)) (imul_px (-19669157/10000000000) (19669157/10000000000) pt120.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67810907/156250000) := sin_encl2 _ (455/1024) (iadd (2128612431/5000000000) (67810907/156250000) (imul_nn (2149269477/5000000000) (1074645989/2500000000) pt120.2 hd4.1 (by norm_num)) (imul_px (-10328523/2500000000) (10328523/2500000000) pt120.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9009199493/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (904863233/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2128612431/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67810907/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (988901299/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (401618351/1000000000) := imul_nn (988901299/2500000000) (401618351/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (373837893/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1926238833/10000000000) := imul_nn (373837893/2000000000) (1926238833/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1322431033/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1401960457/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (496573399/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (657725959/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91726694943303486831/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (458850748835215649/20480000000000000) := imul_nn (91726694943303486831/4096000000000000000) (458850748835215649/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3716509/1048576) (3727971/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3635/1024) (5731/1048576) (by norm_num) hx5
  have hc5r : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9156487111/10000000000) := cos_encl2 _ (3635/1024) (isub (-9200016931/10000000000) (-9156487111/10000000000) (imul_py (-1835664113/2000000000) (-9178183477/10000000000) pt121.1 hd5.1 (by norm_num)) (imul_nx (-10848183/5000000000) (10848183/5000000000) pt121.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-979866409/2500000000) := sin_encl2 _ (3635/1024) (iadd (-502481661/1250000000) (-979866409/2500000000) (imul_py (-992422277/2500000000) (-496203727/1250000000) pt121.2 hd5.1 (by norm_num)) (imul_nx (-2508209/500000000) (2508209/500000000) pt121.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9200016931/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9156487111/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-502481661/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-979866409/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-895727769/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-55021863/156250000) := imul_px (-895727769/2500000000) (-55021863/156250000) hp5 hc5 (by norm_num)
  have hi5 : (-195689543/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1507346989/10000000000) := imul_px (-195689543/1250000000) (-1507346989/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-93804901/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-358739159/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (917350651/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1123556847/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (102117747429661307153/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1021661249354344439/40960000000000000) := imul_nn (102117747429661307153/4096000000000000000) (1021661249354344439/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6376867/1048576) (6389341/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12467/2048) (6237/1048576) (by norm_num) hx6
  have hc6r : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9590359/9765625) := cos_encl2 _ (12467/2048) (isub (9797212001/10000000000) (9590359/9765625) (imul_nn (9808783049/10000000000) (1226119571/1250000000) pt122.1 hd6.1 (by norm_num)) (imul_nx (-1446381/1250000000) (1446381/1250000000) pt122.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1886967257/10000000000) := sin_encl2 _ (12467/2048) (iadd (-2003690329/10000000000) (-1886967257/10000000000) (imul_py (-972673/5000000) (-972655793/5000000000) pt122.2 hd6.1 (by norm_num)) (imul_px (-58344329/10000000000) (58344329/10000000000) pt122.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9797212001/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9590359/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2003690329/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1886967257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3381232617/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (68741181/200000000) := imul_nn (3381232617/10000000000) (68741181/200000000) hp6 hc6 (by norm_num)
  have hi6 : (-350632993/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-325616881/5000000000) := imul_px (-350632993/5000000000) (-325616881/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2443183607/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (679895183/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (43216933/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (94464617/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110903257125056222347/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1386947458739809401/51200000000000000) := imul_nn (110903257125056222347/4096000000000000000) (1386947458739809401/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2037641/1048576) (2051191/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3993/2048) (6775/1048576) (by norm_num) hx7
  have hc7r : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-909745239/2500000000) := cos_encl2 _ (3993/2048) (isub (-3759115019/10000000000) (-909745239/2500000000) (imul_py (-1849543297/5000000000) (-3699009381/10000000000) pt123.1 hd7.1 (by norm_num)) (imul_px (-2401137/400000000) (2401137/400000000) pt123.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2328645399/2500000000) := sin_encl2 _ (3993/2048) (iadd (72395211/78125000) (2328645399/2500000000) (imul_nn (4645243669/5000000000) (4645340633/5000000000) pt123.2 hd7.1 (by norm_num)) (imul_nx (-2390033/1000000000) (2390033/1000000000) pt123.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3759115019/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-909745239/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (72395211/78125000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2328645399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-30050463/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1146047559/10000000000) := imul_px (-30050463/250000000) (-1146047559/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2918385547/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2978440279/10000000000) := imul_nn (2918385547/10000000000) (2978440279/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1241165087/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1573533173/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (783617553/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (862690841/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118513611784905604693/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5928487835331752677/204800000000000000) := imul_nn (118513611784905604693/4096000000000000000) (5928487835331752677/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (996473/262144) (1000071/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7799/2048) (1799/262144) (by norm_num) hx8
  have hc8r : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1563442121/2000000000) := cos_encl2 _ (7799/2048) (isub (-1580450417/2000000000) (-1563442121/2000000000) (imul_py (-7859823887/10000000000) (-7859638803/10000000000) pt124.1 hd8.1 (by norm_num)) (imul_nx (-21214099/5000000000) (21214099/5000000000) pt124.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-191512629/312500000) := sin_encl2 _ (7799/2048) (iadd (-1559107001/2500000000) (-191512629/312500000) (imul_py (-6182488859/10000000000) (-6182343273/10000000000) pt124.2 hd8.1 (by norm_num)) (imul_nx (-10787829/2000000000) (10787829/2000000000) pt124.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1580450417/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1563442121/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1559107001/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-191512629/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2336666847/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1137134629/5000000000) := imul_px (-2336666847/10000000000) (-1137134629/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2305111/12500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1782943023/10000000000) := imul_px (-2305111/12500000) (-1782943023/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-3423443/31250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-140147217/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (322595353/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1667820341/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31306605084017460253/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6264287269988103461/204800000000000000) := imul_nn (31306605084017460253/1024000000000000000) (6264287269988103461/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (356511/65536) (357473/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (2789/512) (481/65536) (by norm_num) hx9
  have hc9r : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6759408991/10000000000) := cos_encl2 _ (2789/512) (isub (1662580813/2500000000) (6759408991/10000000000) (imul_nn (268191033/400000000) (3352478209/5000000000) pt125.1 hd9.1 (by norm_num)) (imul_nx (-54452573/10000000000) (54452573/10000000000) pt125.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7369723977/10000000000) := sin_encl2 _ (2789/512) (iadd (-7468345561/10000000000) (-7369723977/10000000000) (imul_py (-7419134683/10000000000) (-1483786971/2000000000) pt125.2 hd9.1 (by norm_num)) (imul_px (-24605439/5000000000) (24605439/5000000000) pt125.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1662580813/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6759408991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7468345561/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7369723977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1804101611/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (932722573/5000000000) := imul_nn (1804101611/10000000000) (932722573/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-82443829/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-124953803/625000000) := imul_px (-82443829/400000000) (-124953803/625000000) hp9 hs9 (by norm_num)
  have hS9 : (708599851/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1164709061/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-770714313/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-331440507/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13123123220495631823/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3282335050064284119/102400000000000000) := imul_nn (13123123220495631823/409600000000000000) (3282335050064284119/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (163213/262144) (167283/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1291/2048) (2035/262144) (by norm_num) hx10
  have hc10r : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4061923147/5000000000) := cos_encl2 _ (1291/2048) (isub (8032086797/10000000000) (4061923147/5000000000) (imul_nn (8077844843/10000000000) (1009761031/1250000000) pt126.1 hd10.1 (by norm_num)) (imul_px (-22879023/5000000000) (22879023/5000000000) pt126.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2978577589/5000000000) := sin_encl2 _ (1291/2048) (iadd (5831558641/10000000000) (2978577589/5000000000) (imul_nn (1178853621/2000000000) (2947222857/5000000000) pt126.2 hd10.1 (by norm_num)) (imul_px (-7838683/1250000000) (7838683/1250000000) pt126.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8032086797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4061923147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5831558641/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2978577589/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (204681287/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (421555227/2000000000) := imul_nn (204681287/1000000000) (421555227/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (371513331/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1545616333/10000000000) := imul_nn (371513331/2500000000) (1545616333/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2755412721/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (818121299/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (715339011/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (607087913/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68331622641272077981/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6836399422750698813/204800000000000000) := imul_nn (68331622641272077981/2048000000000000000) (6836399422750698813/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (255475/131072) (257549/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (501/256) (1037/131072) (by norm_num) hx11
  have hc11r : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3693627253/10000000000) := cos_encl2 _ (501/256) (isub (-3840322347/10000000000) (-3693627253/10000000000) (imul_py (-3013627/8000000) (-75338317/200000000) pt127.1 hd11.1 (by norm_num)) (imul_px (-73288597/10000000000) (73288597/10000000000) pt127.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1161642871/1250000000) := sin_encl2 _ (501/256) (iadd (92332459/100000000) (1161642871/1250000000) (imul_nn (4631524737/5000000000) (4631669697/5000000000) pt127.2 hd11.1 (by norm_num)) (imul_nx (-14901787/5000000000) (14901787/5000000000) pt127.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-3840322347/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3693627253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (92332459/100000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1161642871/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-942273459/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-889458991/10000000000) := imul_px (-942273459/10000000000) (-889458991/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1111724739/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2280194519/10000000000) := imul_nn (1111724739/5000000000) (2280194519/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (906569631/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (476605241/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2938788489/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (698874069/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141622284691314081559/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7084468858548133943/204800000000000000) := imul_nn (141622284691314081559/4096000000000000000) (7084468858548133943/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3313211/1048576) (3330501/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (811/256) (8645/1048576) (by norm_num) hx12
  have hc12r : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4997003819/5000000000) := cos_encl2 _ (811/256) (isub (-9998696039/10000000000) (-4997003819/5000000000) (imul_py (-999652171/1000000000) (-9996181967/10000000000) pt128.1 hd12.1 (by norm_num)) (imul_nx (-2174329/10000000000) (2174329/10000000000) pt128.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3626099/200000000) := sin_encl2 _ (811/256) (iadd (-346146851/10000000000) (-3626099/200000000) (imul_py (-263730383/10000000000) (-131860709/5000000000) pt128.2 hd12.1 (by norm_num)) (imul_nx (-20604117/2500000000) (20604117/2500000000) pt128.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9998696039/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4997003819/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-346146851/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3626099/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-233136827/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2285470319/10000000000) := imul_px (-233136827/1000000000) (-2285470319/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-80710103/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-41461553/10000000000) := imul_px (-80710103/10000000000) (-41461553/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-32389313/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (48777943/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1429039193/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (431613599/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (146184158729751918807/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (731267061812538793/20480000000000000) := imul_nn (146184158729751918807/4096000000000000000) (731267061812538793/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2240577/524288) (2249663/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4385/1024) (4543/524288) (by norm_num) hx13
  have hc13r : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4091270949/10000000000) := cos_encl2 _ (4385/1024) (isub (-4248941079/10000000000) (-4091270949/10000000000) (imul_py (-4170184293/10000000000) (-834005547/2000000000) pt129.1 hd13.1 (by norm_num)) (imul_nx (-39378393/5000000000) (39378393/5000000000) pt129.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1810500817/2000000000) := sin_encl2 _ (4385/1024) (iadd (-4562557653/5000000000) (-1810500817/2000000000) (imul_py (-1817796061/2000000000) (-4544319543/5000000000) pt129.2 hd13.1 (by norm_num)) (imul_nx (-36135001/10000000000) (36135001/10000000000) pt129.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4248941079/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4091270949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4562557653/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1810500817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-118165267/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-178436667/2000000000) := imul_px (-118165267/1250000000) (-178436667/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1015096859/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1974079299/10000000000) := imul_px (-1015096859/5000000000) (-1974079299/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-182943893/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-794627449/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (206971167/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1478829493/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1880097429833861747/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (940494055841956169/25600000000000000) := imul_nn (1880097429833861747/51200000000000000) (940494055841956169/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5562405/1048576) (5580763/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5441/1024) (9179/1048576) (by norm_num) hx14
  have hc14r : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5727591833/10000000000) := cos_encl2 _ (5441/1024) (isub (223319467/400000000) (5727591833/10000000000) (imul_nn (353448807/625000000) (1413849399/2500000000) pt130.1 hd14.1 (by norm_num)) (imul_nx (-72194237/10000000000) (72194237/10000000000) pt130.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2049347061/2500000000) := sin_encl2 _ (5441/1024) (iadd (-4148358203/5000000000) (-2049347061/2500000000) (imul_py (-8247210319/10000000000) (-8246894331/10000000000) pt130.2 hd14.1 (by norm_num)) (imul_px (-49506087/10000000000) (49506087/10000000000) pt130.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (223319467/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5727591833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4148358203/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2049347061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1165071823/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1220149119/10000000000) := imul_nn (1165071823/10000000000) (1220149119/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1767449831/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-13364467/78125000) := imul_px (-1767449831/10000000000) (-13364467/78125000) hp14 hs14 (by norm_num)
  have hS14 : (-298479321/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (42552167/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-939565163/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-231822283/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (154339905111364738103/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (30158793450566209/800000000000000) := imul_nn (154339905111364738103/4096000000000000000) (30158793450566209/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6568597/1048576) (6587755/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (803/128) (9579/1048576) (by norm_num) hx15
  have hc15r : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000415379/10000000000) := cos_encl2 _ (803/128) (isub (2499554297/2500000000) (10000415379/10000000000) (imul_nn (9999107661/10000000000) (4999762453/5000000000) pt131.1 hd15.1 (by norm_num)) (imul_nx (-890473/10000000000) (890473/10000000000) pt131.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6124337/10000000000) := sin_encl2 _ (803/128) (iadd (-47206163/2500000000) (-6124337/10000000000) (imul_py (-97476529/10000000000) (-4873623/500000000) pt131.2 hd15.1 (by norm_num)) (imul_px (-91348123/10000000000) (91348123/10000000000) pt131.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2499554297/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (10000415379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-47206163/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6124337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1001355013/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (511496153/2500000000) := imul_nn (1001355013/5000000000) (511496153/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-38631629/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-245349/2000000000) := imul_px (-38631629/10000000000) (-245349/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (340846141/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1235753141/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-122274599/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-58262257/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (79009074523279161053/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1976162611777041819/51200000000000000) := imul_nn (79009074523279161053/2048000000000000000) (1976162611777041819/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (922245/1048576) (941435/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (455/512) (9595/1048576) (by norm_num) hx16
  have hc16r : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6375464631/10000000000) := cos_encl2 _ (455/512) (isub (6233141819/10000000000) (6375464631/10000000000) (imul_nn (3152085627/5000000000) (1576108799/2500000000) pt132.1 hd16.1 (by norm_num)) (imul_px (-14205887/2000000000) (14205887/2000000000) pt132.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7820040013/10000000000) := sin_encl2 _ (455/512) (iadd (616347/800000) (7820040013/10000000000) (imul_nn (7762026267/10000000000) (3881175623/5000000000) pt132.2 hd16.1 (by norm_num)) (imul_px (-57688767/10000000000) (57688767/10000000000) pt132.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6233141819/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6375464631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (616347/800000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7820040013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1201601413/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1255952263/10000000000) := imul_nn (1201601413/10000000000) (1255952263/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1485212931/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (77026519/500000000) := imul_nn (1485212931/10000000000) (77026519/500000000) hp16 hs16 (by norm_num)
  have hS16 : (1452916059/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (745491709/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (507016139/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (163435169/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40368332029435586267/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (8077491243906823461/204800000000000000) := imul_nn (40368332029435586267/1024000000000000000) (8077491243906823461/204800000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (451693/262144) (456595/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (887/512) (2451/262144) (by norm_num) hx17
  have hc17r : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758438901/5000000000) := cos_encl2 _ (887/512) (isub (-850753739/5000000000) (-758438901/5000000000) (imul_py (-160922781/1000000000) (-160915747/1000000000) pt133.1 hd17.1 (by norm_num)) (imul_px (-23069917/2500000000) (23069917/2500000000) pt133.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4942357997/5000000000) := sin_encl2 _ (887/512) (iadd (9854192601/10000000000) (4942357997/5000000000) (imul_nn (9869238597/10000000000) (4934834999/5000000000) pt133.2 hd17.1 (by norm_num)) (imul_nx (-3761499/2500000000) (3761499/2500000000) pt133.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-850753739/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-758438901/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9854192601/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4942357997/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-161747669/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-282079311/10000000000) := imul_px (-161747669/5000000000) (-282079311/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1832490303/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (469827429/2500000000) := imul_nn (1832490303/10000000000) (469827429/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (129116839/500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1722689617/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1169753221/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (796697767/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (24099/131072) := rpow_mid 18 (by norm_num) rp136 rp137 h1 h2
  have hx18r : (20591369699715312679/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (412022494088225903/10240000000000000) := imul_nn (20591369699715312679/512000000000000000) (412022494088225903/10240000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (330065/131072) (332591/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (5177/2048) (1263/131072) (by norm_num) hx18
  have hc18r : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8119001659/10000000000) := cos_encl2 _ (5177/2048) (isub (-2057594149/2500000000) (-8119001659/10000000000) (imul_py (-817487889/1000000000) (-1634899873/2000000000) pt134.1 hd18.1 (by norm_num)) (imul_px (-27748853/5000000000) (27748853/5000000000) pt134.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (583823041/1000000000) := sin_encl2 _ (5177/2048) (iadd (5680417977/10000000000) (583823041/1000000000) (imul_nn (11518381/20000000) (5759457887/10000000000) pt134.2 hd18.1 (by norm_num)) (imul_nx (-78772523/10000000000) (78772523/10000000000) pt134.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-2057594149/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-8119001659/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5680417977/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (583823041/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1513243451/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1459433339/10000000000) := imul_px (-1513243451/10000000000) (-1459433339/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1021085069/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1073421591/10000000000) := imul_nn (1021085069/10000000000) (1073421591/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1069093329/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (397189179/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3360591511/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4260212659/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2988481/16777216) := rpow_mid 19 (by norm_num) rp138 rp139 h1 h2
  have hx19r : (167812410739579284507/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1049324441200759367/25600000000000000) := imul_nn (167812410739579284507/4096000000000000000) (1049324441200759367/25600000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1714639/524288) (1724977/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3359/1024) (5169/524288) (by norm_num) hx19
  have hc19r : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977976401/2000000000) := cos_encl2 _ (3359/1024) (isub (-4958810547/5000000000) (-1977976401/2000000000) (imul_py (-9903992221/10000000000) (-4951755439/5000000000) pt135.1 hd19.1 (by norm_num)) (imul_nx (-13628873/10000000000) (13628873/10000000000) pt135.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1003637/7812500) := sin_encl2 _ (3359/1024) (iadd (-29600223/200000000) (-1003637/7812500) (imul_py (-10799741/78125000) (-691149831/5000000000) pt135.2 hd19.1 (by norm_num)) (imul_nx (-48822151/5000000000) (48822151/5000000000) pt135.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4958810547/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1977976401/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-29600223/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1003637/7812500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1766599549/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-430398563/2500000000) := imul_px (-1766599549/10000000000) (-430398563/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-131815231/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-8945123/400000000) := imul_px (-131815231/5000000000) (-8945123/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-34875311/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (264351643/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3096961049/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (504573073/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-109458103/10000000000) (28881117/1000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (43092065689/10000000000) (56192884029/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-33565391431/10000000000) (-8177572697/2500000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1883443231/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (23771404411/10000000000) := iadd (1883443231/2000000000) (23771404411/10000000000) (iadd (21491303793/5000000000) (56481695199/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9709913249/10000000000) (1840006187/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-334279661/2000000000) (-629070213/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (-2504489389/5000000000) (-169957337/400000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-2101419699/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (10360389457/10000000000) := isub (-2101419699/5000000000) (10360389457/10000000000) (isub (-8451772823/10000000000) (5351410679/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (21856177/312500000) (365741313/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-3669972887/10000000000) (-3111629609/10000000000) hT hi19 (by norm_num)
  have hY := iadd (-2970575223/10000000000) (-2380146983/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-12296326451/5000000000) (-23954790333/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (18169781/2000000000) (109159489/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-24701812391/10000000000) (-12022819619/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-970186314583/5000000000) (-969229831993/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11957607269/5000000000) (26101684571/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (13348964061/400000000) (171393070579/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-688119917/10000000000) (-534811339/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (41629497701/1250000000) (342251329819/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-230556121/500000000) (-1029307397/2500000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (5418675039/1250000000) (12788533317/2500000000) hw hi19 (by norm_num)
  have hZI := isub (-6970656961/1250000000) (-474666299/100000000) g3 g4 (by norm_num)
  have hPR2 : (482718951/400000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (26757794347/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3787697883/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (562577717/250000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (482718951/400000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3787697883/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (75/128) (19/32) (14255/1024) (2988481/16777216) (482718951/400000000) (3787697883/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3300975871/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-327942661/500000000) := imul_px (-3300975871/5000000000) (-327942661/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-307454049/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-374192209/2500000000) := imul_px (-307454049/2000000000) (-374192209/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1699024129/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (172057339/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-307454049/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-374192209/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt143.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2475068771/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-489218383/1000000000) := imul_px (-2475068771/5000000000) (-489218383/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2115462287/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (33904419/156250000) := imul_nn (2115462287/10000000000) (33904419/156250000) hp3 hs3 (by norm_num)
  have hS3 : (-388022321/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-29020741/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (289096021/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (33655699/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2033767863/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4130796581/10000000000) := imul_nn (2033767863/5000000000) (4130796581/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (246046123/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (507158877/2500000000) := imul_nn (246046123/1250000000) (507158877/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1257723221/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2679759531/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1273280513/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (168859343/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-185159123/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-363953181/1000000000) := imul_px (-185159123/500000000) (-363953181/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-66595557/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-50161159/312500000) := imul_px (-66595557/400000000) (-50161159/312500000) hp5 hs5 (by norm_num)
  have hS5 : (-593868009/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-959772279/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (881672101/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2741481/25000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (110449861/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3592356003/10000000000) := imul_nn (110449861/312500000) (3592356003/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-27588603/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-637373433/10000000000) := imul_px (-27588603/400000000) (-637373433/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1173329767/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (658145931/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (95978513/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (459218967/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-648760751/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-49530679/400000000) := imul_px (-648760751/5000000000) (-49530679/400000000) hp7 hc7 (by norm_num)
  have hi7 : (607706357/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3101770049/10000000000) := imul_nn (607706357/2000000000) (3101770049/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (65571127/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1394316749/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3230488811/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (445123627/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2427179911/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-472307489/2000000000) := imul_px (-2427179911/10000000000) (-472307489/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-19692547/100000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-76190067/400000000) := imul_px (-19692547/100000000) (-76190067/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-1378041879/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-120902587/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1261234111/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1656237341/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (965263461/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1995139211/10000000000) := imul_nn (965263461/5000000000) (1995139211/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-267679687/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2076451723/10000000000) := imul_px (-267679687/1250000000) (-2076451723/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (552485043/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (205583703/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-176040677/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-210107191/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp165 rp166 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2135742217/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (220029177/1000000000) := imul_nn (2135742217/10000000000) (220029177/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (800628627/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (166451599/1000000000) := imul_nn (800628627/5000000000) (166451599/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (134411363/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (645642057/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (721053869/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (155537701/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1034488113/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-244334101/2500000000) := imul_px (-1034488113/10000000000) (-244334101/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (584059393/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (149807307/625000000) := imul_nn (584059393/2500000000) (149807307/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1653739147/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2250873881/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3057291441/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (91030463/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt170.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt170.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt170.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt170.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-98804303/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-605196579/2500000000) := imul_px (-98804303/400000000) (-605196579/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (-126847927/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-20969321/2500000000) := imul_px (-126847927/10000000000) (-20969321/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-204092107/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-33982487/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1465221757/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (889335309/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-9680191/100000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-182495567/2000000000) := imul_px (-9680191/100000000) (-182495567/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2171634041/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2112538309/10000000000) := imul_px (-2171634041/10000000000) (-2112538309/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-223048441/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-108239027/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (758809473/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1444802927/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (254252169/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1330792447/10000000000) := imul_nn (254252169/2000000000) (1330792447/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-928966299/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-898467133/5000000000) := imul_px (-928966299/5000000000) (-898467133/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-513126683/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (248402177/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1758597/16000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-352131339/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt179.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (426801033/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2180049137/10000000000) := imul_nn (426801033/2000000000) (2180049137/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-170071/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (37627891/10000000000) := imul_px (-170071/1250000000) (37627891/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (810439241/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1214225657/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1100483693/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-39312931/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp183 rp184 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (313166167/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (655572663/5000000000) := imul_nn (313166167/2500000000) (655572663/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1608095883/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (833819467/5000000000) := imul_nn (1608095883/10000000000) (833819467/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (57470863/200000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (23372479/62500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (50761219/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (676567743/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt185.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt185.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt185.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt185.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-191518471/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-33760173/1000000000) := imul_px (-191518471/5000000000) (-33760173/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (390329791/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (400463813/2000000000) := imul_nn (390329791/2000000000) (400463813/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (77828319/312500000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (340199491/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (491852229/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3355454551/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp189 rp190 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1640306563/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-197851889/1250000000) := imul_px (-1640306563/10000000000) (-197851889/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (531147617/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (559023367/5000000000) := imul_nn (531147617/5000000000) (559023367/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (170039929/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (909589899/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3521556379/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (894700257/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-471908001/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1838892917/10000000000) := imul_px (-471908001/2500000000) (-1838892917/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-159523687/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-275909479/10000000000) := imul_px (-159523687/5000000000) (-275909479/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1037432359/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19713119/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (640501801/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2098795903/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp195 rp196 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1206225881/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-287634101/2500000000) := imul_px (-1206225881/10000000000) (-287634101/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1432241533/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1375768811/10000000000) := imul_px (-1432241533/10000000000) (-1375768811/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-876429/3906250) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1170249523/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (110641717/625000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (564364599/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp198 rp199 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt197.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt197.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt197.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt197.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-26267467/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-15741513/10000000000) := imul_px (-26267467/5000000000) (-15741513/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-225510547/1250000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-220113819/1250000000) := imul_px (-225510547/1250000000) (-220113819/1250000000) hp21 hs21 (by norm_num)
  have hS21 : (-1148096587/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-296497759/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-4227113/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1060912443/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (8812562034521870423/204800000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (176334698836783024011/4096000000000000000) := imul_nn (8812562034521870423/204800000000000000) (176334698836783024011/4096000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5589929/1048576) (5611607/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10939/2048) (10839/1048576) (by norm_num) hx22
  have hc22r : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5966304869/10000000000) := cos_encl2 _ (10939/2048) (isub (5798809487/10000000000) (5966304869/10000000000) (imul_nn (2941200017/5000000000) (2941357161/5000000000) pt200.1 hd22.1 (by norm_num)) (imul_nx (-83590547/10000000000) (83590547/10000000000) pt200.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4012697243/5000000000) := sin_encl2 _ (10939/2048) (iadd (-1018430537/1250000000) (-4012697243/5000000000) (imul_py (-505414713/625000000) (-4043101687/5000000000) pt200.2 hd22.1 (by norm_num)) (imul_px (-7601111/1250000000) (7601111/1250000000) pt200.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5798809487/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (5966304869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-1018430537/1250000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-4012697243/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (62175333/625000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (131069917/1250000000) := imul_nn (62175333/625000000) (131069917/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-1431887737/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-172097937/1250000000) := imul_px (-1431887737/10000000000) (-172097937/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-650693923/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-1374317/100000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1465704641/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-315871053/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp204 rp205 h1 h2
  have hx23r : (4469647004805657653/102400000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (178870538536161391209/4096000000000000000) := imul_nn (4469647004805657653/102400000000000000) (178870538536161391209/4096000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6238461/1048576) (6260483/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (6103/1024) (11011/1048576) (by norm_num) hx23
  have hc23r : (9448285697/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9515515639/10000000000) := cos_encl2 _ (6103/1024) (isub (9448285697/10000000000) (9515515639/10000000000) (imul_nn (948163927/1000000000) (4741081033/5000000000) pt203.1 hd23.1 (by norm_num)) (imul_nx (-33353573/10000000000) (33353573/10000000000) pt203.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-818956843/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3076509627/10000000000) := sin_encl2 _ (6103/1024) (iadd (-818956843/2500000000) (-3076509627/10000000000) (imul_py (-3176256061/10000000000) (-1588040469/5000000000) pt203.2 hd23.1 (by norm_num)) (imul_px (-99571311/10000000000) (99571311/10000000000) pt203.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9448285697/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9515515639/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-818956843/2500000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-3076509627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (316062009/2000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1631025841/10000000000) := imul_nn (316062009/2000000000) (1631025841/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-140374923/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-64321709/1250000000) := imul_px (-140374923/2500000000) (-64321709/1250000000) hp23 hs23 (by norm_num)
  have hS23 : (278922199/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1493594141/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2027204333/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-33217789/400000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp207 rp208 h1 h2
  have hx24r : (9060631470319299851/204800000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (181298436859910446621/4096000000000000000) := imul_nn (9060631470319299851/204800000000000000) (181298436859910446621/4096000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (271619/1048576) (293629/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (69/256) (11005/1048576) (by norm_num) hx24
  have hc24r : (9610480803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666904753/10000000000) := cos_encl2 _ (69/256) (isub (9610480803/10000000000) (9666904753/10000000000) (imul_nn (9638427347/10000000000) (9638958209/10000000000) pt206.1 hd24.1 (by norm_num)) (imul_px (-1746659/625000000) (1746659/625000000) pt206.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1280743543/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (172747441/625000000) := sin_encl2 _ (69/256) (iadd (1280743543/5000000000) (172747441/625000000) (imul_nn (166415609/625000000) (1331398199/5000000000) pt206.2 hd24.1 (by norm_num)) (imul_px (-50581329/5000000000) (50581329/5000000000) pt206.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (9610480803/10000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9666904753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1280743543/5000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (172747441/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (784445897/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (32355567/200000000) := imul_nn (784445897/5000000000) (32355567/200000000) hp24 hc24 (by norm_num)
  have hi24 : (8363153/200000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (462554793/10000000000) := imul_nn (8363153/200000000) (462554793/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (1847813993/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3111372491/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1609046683/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-91972483/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-272245093/2000000000) (-31759303/400000000) hM hS24 (by norm_num)
  have e2 := imul_px (-4481996393/2000000000) (-5121358379/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (2353337691/625000000) (97066701/25000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (6941097813/5000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (16455669723/5000000000) := iadd (6941097813/5000000000) (16455669723/5000000000) (iadd (-2377120743/1000000000) (-2957670477/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (25723230927/10000000000) (84635957/19531250) hT hS24 (by norm_num)
  have f2 := imul_nx (31615541/2000000000) (175989481/2500000000) hM hI24 (by norm_num)
  have f3 := icmul (25089459/25000000) (1387664379/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (13917957971/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (33139748679/10000000000) := isub (13917957971/10000000000) (33139748679/10000000000) (isub (25019273003/10000000000) (43175532279/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-707778029/10000000000) (-84266649/1250000000) hM hr24 (by norm_num)
  have u2 := imul_nn (90955159/156250000) (6442227363/10000000000) hT hi24 (by norm_num)
  have hY := iadd (5113352147/10000000000) (5768094171/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (21840383323/10000000000) (5632898043/2500000000) hT hr24 (by norm_num)
  have v2 := imul_py (-101183861/5000000000) (-35935423/2000000000) hM hi24 (by norm_num)
  have hYI := isub (11010030219/5000000000) (11366979947/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-77689798379/400000000) (-970165562629/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8700561523/5000000000) (19585533143/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-39276523073/1250000000) (-152208479003/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (90955159/1250000000) (905938223/10000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-19592783957/625000000) (-303511019783/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (546009583/2000000000) (63370103/200000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-89839471519/10000000000) (-16227286071/2000000000) hw hi24 (by norm_num)
  have hZI := isub (8386647827/1000000000) (93007976669/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4954830271/5000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (14650402833/5000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2842181073/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (2806582853/1250000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4954830271/5000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2842181073/10000000000)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 24 σ t (9/16) (73/128) (57047/4096) (2807705/16777216) (4954830271/5000000000) (2842181073/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt209.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt209.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt209.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt209.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-659449381/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6551340683/10000000000) := imul_px (-659449381/1000000000) (-6551340683/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-313863891/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-152894411/1000000000) := imul_px (-313863891/2000000000) (-152894411/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (340550619/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3448659317/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-313863891/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-152894411/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt210.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt210.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt210.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt210.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-993161587/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4907633697/10000000000) := imul_px (-993161587/2000000000) (-4907633697/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (415810321/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2134095743/10000000000) := imul_nn (415810321/2000000000) (2134095743/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-312060349/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-72948719/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (10194643/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (605151633/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt211.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt211.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt211.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt211.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2024791763/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (82266131/200000000) := imul_nn (2024791763/5000000000) (82266131/200000000) hp4 hc4 (by norm_num)
  have hi4 : (1001946253/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2065013217/10000000000) := imul_nn (1001946253/5000000000) (2065013217/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2489281781/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (265433217/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (157101541/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (53403297/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp150 rp151 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt212.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt212.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt212.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt212.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-921412699/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3621518471/10000000000) := imul_px (-921412699/2500000000) (-3621518471/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-852347987/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-32880749/200000000) := imul_px (-852347987/5000000000) (-32880749/200000000) hp5 hs5 (by norm_num)
  have hS5 : (-239273803/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-967186301/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (404464341/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5130637/50000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp153 rp154 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt213.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt213.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt213.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt213.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (442757961/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3599741727/10000000000) := imul_nn (442757961/1250000000) (3599741727/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-161999491/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1163067/19531250) := imul_px (-161999491/2500000000) (-1163067/19531250) hp6 hs6 (by norm_num)
  have hS6 : (2345694673/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1316277713/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (80465359/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (53829637/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp156 rp157 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt214.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt214.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt214.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt214.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1336987739/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1276549153/10000000000) := imul_px (-1336987739/10000000000) (-1276549153/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3021890527/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (771433109/2500000000) := imul_nn (3021890527/10000000000) (771433109/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (504353467/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1356006273/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (636564249/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (879092383/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp159 rp160 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt215.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt215.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt215.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt215.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-150034703/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-583689791/2500000000) := imul_px (-150034703/625000000) (-583689791/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2001970119/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-30267779/156250000) := imul_px (-2001970119/10000000000) (-30267779/156250000) hp8 hs8 (by norm_num)
  have hS8 : (-695924157/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-978752891/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (590425563/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (394807919/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp162 rp163 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt216.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt216.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt216.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt216.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (196081007/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2026214423/10000000000) := imul_nn (196081007/1000000000) (2026214423/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-42255417/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1023586959/5000000000) := imul_px (-42255417/200000000) (-1023586959/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (142240439/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (261865383/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-232979931/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-233971121/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp165 rp166 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt217.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt217.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt217.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt217.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (210989283/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2174596117/10000000000) := imul_nn (210989283/1000000000) (2174596117/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (408691731/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (849174497/5000000000) := imul_nn (408691731/2500000000) (849174497/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1339427293/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3222057649/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (878559/12500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (38450211/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp168 rp169 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt218.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt218.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt218.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt218.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1072589887/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1015230097/10000000000) := imul_px (-1072589887/10000000000) (-1015230097/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2319629119/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (595126687/2500000000) := imul_nn (2319629119/10000000000) (595126687/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1606264699/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (68963361/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3022476319/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (7221827/20000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp171 rp172 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt219.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt219.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt219.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt219.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1234198803/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2418480183/10000000000) := imul_px (-1234198803/5000000000) (-2418480183/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-166412059/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-30771653/2500000000) := imul_px (-166412059/10000000000) (-30771653/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-862132907/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-211652631/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (142803213/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (435978361/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp174 rp175 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt220.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt220.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt220.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt220.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-116375617/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-219002497/2500000000) := imul_px (-116375617/1250000000) (-219002497/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2187209973/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2128460049/10000000000) := imul_px (-2187209973/10000000000) (-2128460049/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1793137843/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1087662619/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (668854287/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1359366839/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt221.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt221.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt221.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt221.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (325615219/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1361658273/10000000000) := imul_nn (325615219/2500000000) (1361658273/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1835270179/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1774606117/10000000000) := imul_px (-1835270179/10000000000) (-1774606117/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-490676967/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (136997827/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-291603973/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-207619639/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp180 rp181 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt222.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt222.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt222.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt222.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (133311109/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (544932503/2500000000) := imul_nn (133311109/625000000) (544932503/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (36764227/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (77392859/10000000000) := imul_nn (36764227/10000000000) (77392859/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1642300777/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1226862833/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-225930333/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-337846419/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3451397/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp183 rp184 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt223.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt223.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt223.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt223.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1222426733/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (640085539/5000000000) := imul_nn (1222426733/10000000000) (640085539/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (815907803/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (169090917/1000000000) := imul_nn (815907803/5000000000) (169090917/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (286472751/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (466737093/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (502163941/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1353062751/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (416763/2097152) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp186 rp187 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt224.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt224.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt224.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt224.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-210594989/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-374610421/10000000000) := imul_px (-210594989/5000000000) (-374610421/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1944114623/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1995428903/10000000000) := imul_nn (1944114623/10000000000) (1995428903/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (610884383/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3359286323/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (611569641/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1674245827/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3227171/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1650439/8388608) := rpow_mid 18 (by norm_num) rp189 rp190 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt225.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt225.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt225.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt225.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1660711399/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1603330281/10000000000) := imul_px (-1660711399/10000000000) (-1603330281/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1031550037/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (271757959/2500000000) := imul_nn (1031550037/10000000000) (271757959/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (782826133/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (877978021/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3477828601/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (443552349/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3129179/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (200125/1048576) := rpow_mid 19 (by norm_num) rp192 rp193 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt226.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt226.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt226.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt226.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1881781601/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-183242863/1000000000) := imul_px (-1881781601/10000000000) (-183242863/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-71174039/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-311752431/10000000000) := imul_px (-71174039/2000000000) (-311752431/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-274738867/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-19118147/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1560979203/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4123771059/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1519483/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3110935/16777216) := rpow_mid 20 (by norm_num) rp195 rp196 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt227.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt227.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt227.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt227.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-589239169/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-561502287/5000000000) := imul_px (-589239169/5000000000) (-561502287/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-727481383/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-55941067/400000000) := imul_px (-727481383/5000000000) (-55941067/400000000) hp20 hs20 (by norm_num)
  have hS20 : (-1138716903/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-599738581/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (41674891/250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (85163887/312500000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2955571/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1513359/8388608) := rpow_mid 21 (by norm_num) rp198 rp199 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt228.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt228.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt228.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt228.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-660533/400000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (20085013/10000000000) := imul_px (-660533/400000000) (20085013/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-112755109/625000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-880774209/5000000000) := imul_px (-112755109/625000000) (-880774209/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2293947131/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1179392149/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-17135763/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (481847983/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (719547/4194304) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2948543/16777216) := rpow_mid 22 (by norm_num) rp201 rp202 h1 h2
  have hx22r : (176334698836678057531/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88209078491511861381/2048000000000000000) := imul_nn (176334698836678057531/4096000000000000000) (88209078491511861381/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5610847/1048576) (5632673/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (2745/512) (10913/1048576) (by norm_num) hx22
  have hc22r : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6126334133/10000000000) := cos_encl2 _ (2745/512) (isub (5960169281/10000000000) (6126334133/10000000000) (imul_nn (3021544029/5000000000) (1510853839/2500000000) pt229.1 hd22.1 (by norm_num)) (imul_nx (-82918777/10000000000) (82918777/10000000000) pt229.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-197598141/250000000) := sin_encl2 _ (2745/512) (iadd (-2007537547/2500000000) (-197598141/250000000) (imul_py (-3983626829/5000000000) (-796682217/1000000000) pt229.2 hd22.1 (by norm_num)) (imul_px (-6289653/1000000000) (6289653/1000000000) pt229.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6126334133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-197598141/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (204497429/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (134585497/1250000000) := imul_nn (204497429/2000000000) (134585497/1250000000) hp22 hc22 (by norm_num)
  have hi22 : (-705636833/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-677972553/5000000000) := imul_px (-705636833/5000000000) (-677972553/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-635729993/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-102708173/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-154835977/1000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-19612457/500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (2806139/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (718933/4194304) := rpow_mid 23 (by norm_num) rp204 rp205 h1 h2
  have hx23r : (89435269268028183841/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89477598439995751239/2048000000000000000) := imul_nn (89435269268028183841/2048000000000000000) (89477598439995751239/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6260469/1048576) (6282507/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12249/2048) (11019/1048576) (by norm_num) hx23
  have hc23r : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9578034649/10000000000) := cos_encl2 _ (12249/2048) (isub (594684411/625000000) (9578034649/10000000000) (imul_nn (9546229051/10000000000) (4773378087/5000000000) pt230.1 hd23.1 (by norm_num)) (imul_nx (-1251139/400000000) (1251139/400000000) pt230.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-575199091/2000000000) := sin_encl2 _ (12249/2048) (iadd (-307680469/1000000000) (-575199091/2000000000) (imul_py (-1488241123/5000000000) (-2976317899/10000000000) pt230.2 hd23.1 (by norm_num)) (imul_px (-25080611/2500000000) (25080611/2500000000) pt230.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9578034649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-575199091/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (79573017/500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (328348407/2000000000) := imul_nn (79573017/500000000) (328348407/2000000000) hp23 hc23 (by norm_num)
  have hi23 : (-263692907/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-30064743/625000000) := imul_px (-263692907/5000000000) (-30064743/625000000) hp23 hs23 (by norm_num)
  have hS23 : (160000177/5000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (769516931/5000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-129734099/625000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-218321257/2500000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2738847/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (2807705/16777216) := rpow_mid 24 (by norm_num) rp207 rp208 h1 h2
  have hx24r : (181298436859805366047/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90692122156664932691/2048000000000000000) := imul_nn (181298436859805366047/4096000000000000000) (90692122156664932691/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (293613/1048576) (315667/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (595/2048) (11027/1048576) (by norm_num) hx24
  have hc24r : (596892209/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4805526911/5000000000) := cos_encl2 _ (595/2048) (isub (596892209/625000000) (4805526911/5000000000) (imul_nn (4790199847/5000000000) (149702023/156250000) pt231.1 hd24.1 (by norm_num)) (imul_px (-602487/200000000) (602487/200000000) pt231.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2763662043/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (593065949/2000000000) := sin_encl2 _ (595/2048) (iadd (2763662043/10000000000) (593065949/2000000000) (imul_nn (572883339/2000000000) (2864575093/10000000000) pt231.2 hd24.1 (by norm_num)) (imul_px (-25188663/2500000000) (25188663/2500000000) pt231.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (596892209/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4805526911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2763662043/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (593065949/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1559063373/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1608431571/10000000000) := imul_nn (1559063373/10000000000) (1608431571/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (112790577/2500000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (62031829/1250000000) := imul_nn (112790577/2500000000) (62031829/1250000000) hp24 hs24 (by norm_num)
  have hS24 : (1879063727/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (3147465433/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-406145819/2500000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-94257599/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (668955/4194304) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (85749/524288) := rpow_mid 25 (by norm_num) rp233 rp234 h1 h2
  have hx25r : (22953401147650294129/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (91857059414289478163/2048000000000000000) := imul_nn (22953401147650294129/512000000000000000) (91857059414289478163/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (889779/1048576) (912461/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (55/64) (11341/1048576) (by norm_num) hx25
  have hc25r : (6446806787/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (330551559/500000000) := cos_encl2 _ (55/64) (isub (6446806787/10000000000) (330551559/500000000) (imul_nn (6528728043/10000000000) (1632277481/2500000000) pt232.1 hd25.1 (by norm_num)) (imul_px (-10240157/1250000000) (10240157/1250000000) pt232.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (468955439/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (764496279/1000000000) := sin_encl2 _ (55/64) (iadd (468955439/625000000) (764496279/1000000000) (imul_nn (7573903399/10000000000) (1514869283/2000000000) pt232.2 hd25.1 (by norm_num)) (imul_px (-564931/80000000) (564931/80000000) pt232.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (6446806787/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (330551559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (468955439/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (764496279/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (1028209599/10000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (270313889/2500000000) := imul_nn (1028209599/10000000000) (270313889/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (598354503/5000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1250358419/10000000000) := imul_nn (598354503/5000000000) (1250358419/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (1453636663/5000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (4228720989/10000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-42787427/1000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (873328023/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (2616631/16777216) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (1342047/8388608) := rpow_mid 26 (by norm_num) rp236 rp237 h1 h2
  have hx26r : (185864633204457574239/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (92976300905544686597/2048000000000000000) := imul_nn (185864633204457574239/4096000000000000000) (92976300905544686597/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1462559/1048576) (1485537/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2879/2048) (11489/1048576) (by norm_num) hx26
  have hc26r : (383671791/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1750943601/10000000000) := cos_encl2 _ (2879/2048) (isub (383671791/2500000000) (1750943601/10000000000) (imul_nn (65710643/400000000) (164286469/1000000000) pt235.1 hd26.1 (by norm_num)) (imul_px (-108078911/10000000000) (108078911/10000000000) pt235.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9845534123/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4941063593/5000000000) := sin_encl2 _ (2879/2048) (iadd (9845534123/10000000000) (4941063593/5000000000) (imul_nn (1972706921/2000000000) (616507919/625000000) pt235.2 hd26.1 (by norm_num)) (imul_px (-9000241/5000000000) (9000241/5000000000) pt235.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (383671791/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (1750943601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9845534123/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4941063593/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (29919371/1250000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (280123783/10000000000) := imul_nn (29919371/1250000000) (280123783/10000000000) hp26 hc26 (by norm_num)
  have hi26 : (307108519/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (2529579/16000000) := imul_nn (307108519/2000000000) (2529579/16000000) hp26 hs26 (by norm_num)
  have hS26 : (1573314147/5000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (1127211193/2500000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (44306733/400000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (1227157449/5000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have hL27 := logb27
  have hp27 : (2560913/16777216) ≤ (((27:ℕ)):ℝ)^(-σ) ∧ (((27:ℕ)):ℝ)^(-σ) ≤ (2627715/16777216) := rpow_mid 27 (by norm_num) rp239 rp240 h1 h2
  have hx27r : (23502200711861880881/512000000000000000) ≤ t * Real.log (((27:ℕ)):ℝ) ∧ t * Real.log (((27:ℕ)):ℝ) ≤ (94053296645191219973/2048000000000000000) := imul_nn (23502200711861880881/512000000000000000) (94053296645191219973/2048000000000000000) hT hL27 (by norm_num)
  have hx27 := ared 7 (2013403/1048576) (2036517/1048576) hx27r (by norm_num)
  have hd27 := dtrig _ (3955/2048) (11557/1048576) (by norm_num) hx27
  have hc27r : (-113412849/312500000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1711361393/5000000000) := cos_encl2 _ (3955/2048) (isub (-113412849/312500000) (-1711361393/5000000000) (imul_py (-3526074061/10000000000) (-3525859893/10000000000) pt238.1 hd27.1 (by norm_num)) (imul_px (-103137107/10000000000) (103137107/10000000000) pt238.2 hd27.2 (by norm_num)) (by norm_num))
  have hs27r : (931828209/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (2349144129/2500000000) := sin_encl2 _ (3955/2048) (iadd (931828209/1000000000) (2349144129/2500000000) (imul_nn (4678572559/5000000000) (584857093/625000000) pt238.2 hd27.1 (by norm_num)) (imul_nx (-9715757/2500000000) (9715757/2500000000) pt238.1 hd27.2 (by norm_num)) (by norm_num))
  have hc27 : (-113412849/312500000) ≤ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((27:ℕ)):ℝ)) ≤ (-1711361393/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc27r; exact hc27r
  have hs27 : (931828209/1000000000) ≤ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((27:ℕ)):ℝ)) ≤ (2349144129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs27r; exact hs27r
  have hr27 : (-14210541/250000000) ≤ rr 27 σ t ∧ rr 27 σ t ≤ (-522452311/10000000000) := imul_px (-14210541/250000000) (-522452311/10000000000) hp27 hc27 (by norm_num)
  have hi27 : (14223641/100000000) ≤ ii 27 σ t ∧ ii 27 σ t ≤ (1471729581/10000000000) := imul_nn (14223641/100000000) (1471729581/10000000000) hp27 hs27 (by norm_num)
  have hS27 : (1289103327/5000000000) ≤ SR 27 σ t ∧ SR 27 σ t ≤ (3986392461/10000000000) := SR_step 26 hS26 hr27 (by norm_num)
  have hI27 : (101201297/400000000) ≤ SI 27 σ t ∧ SI 27 σ t ≤ (3926044479/10000000000) := SI_step 26 hI26 hi27 (by norm_num)
  have hL28 := logb28
  have hp28 : (313543/2097152) ≤ (((28:ℕ)):ℝ)^(-σ) ∧ (((28:ℕ)):ℝ)^(-σ) ≤ (1287253/8388608) := rpow_mid 28 (by norm_num) rp242 rp243 h1 h2
  have hx28r : (95046135345955448063/2048000000000000000) ≤ t * Real.log (((28:ℕ)):ℝ) ∧ t * Real.log (((28:ℕ)):ℝ) ≤ (11886390013361934981/256000000000000000) := imul_nn (95046135345955448063/2048000000000000000) (11886390013361934981/256000000000000000) hT hL28 (by norm_num)
  have hx28 := ared 7 (1272417/524288) (1283999/524288) hx28r (by norm_num)
  have hd28 := dtrig _ (4993/2048) (5791/524288) (by norm_num) hx28
  have hc28r : (-3848306527/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1888306569/2500000000) := cos_encl2 _ (4993/2048) (isub (-3848306527/5000000000) (-1888306569/2500000000) (imul_py (-7625152237/10000000000) (-7624687093/10000000000) pt241.1 hd28.1 (by norm_num)) (imul_px (-71460817/10000000000) (71460817/10000000000) pt241.2 hd28.2 (by norm_num)) (by norm_num))
  have hs28r : (6385084783/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (6553926011/10000000000) := sin_encl2 _ (4993/2048) (iadd (6385084783/10000000000) (6553926011/10000000000) (imul_nn (6469308067/10000000000) (6469702727/10000000000) pt241.2 hd28.1 (by norm_num)) (imul_nx (-21055821/2500000000) (21055821/2500000000) pt241.1 hd28.2 (by norm_num)) (by norm_num))
  have hc28 : (-3848306527/5000000000) ≤ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((28:ℕ)):ℝ)) ≤ (-1888306569/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc28r; exact hc28r
  have hs28 : (6385084783/10000000000) ≤ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((28:ℕ)):ℝ)) ≤ (6553926011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs28r; exact hs28r
  have hr28 : (-236212927/2000000000) ≤ rr 28 σ t ∧ rr 28 σ t ≤ (-1129274953/10000000000) := imul_px (-236212927/2000000000) (-1129274953/10000000000) hp28 hc28 (by norm_num)
  have hi28 : (954627341/10000000000) ≤ ii 28 σ t ∧ ii 28 σ t ≤ (502858217/5000000000) := imul_nn (954627341/10000000000) (502858217/5000000000) hp28 hs28 (by norm_num)
  have hS28 : (1397142019/10000000000) ≤ SR 28 σ t ∧ SR 28 σ t ≤ (714279377/2500000000) := SR_step 27 hS27 hr28 (by norm_num)
  have hI28 : (1742329883/5000000000) ≤ SI 28 σ t ∧ SI 28 σ t ≤ (4931760913/10000000000) := SI_step 27 hI27 hi28 (by norm_num)
  have hL29 := logb29
  have hp29 : (614661/4194304) ≤ (((29:ℕ)):ℝ)^(-σ) ∧ (((29:ℕ)):ℝ)^(-σ) ≤ (2524187/16777216) := rpow_mid 29 (by norm_num) rp245 rp246 h1 h2
  have hx29r : (24011765651648051977/512000000000000000) ≤ t * Real.log (((29:ℕ)):ℝ) ∧ t * Real.log (((29:ℕ)):ℝ) ≤ (768740168802797763/16384000000000000) := imul_nn (24011765651648051977/512000000000000000) (768740168802797763/16384000000000000) hT hL29 (by norm_num)
  have hx29 := ared 7 (382157/131072) (385075/131072) hx29r (by norm_num)
  have hd29 := dtrig _ (2997/1024) (1459/131072) (by norm_num) hx29
  have hc29r : (-391753861/400000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436445133/2500000000) := cos_encl2 _ (2997/1024) (isub (-391753861/400000000) (-2436445133/2500000000) (imul_py (-2442529043/2500000000) (-1953902177/2000000000) pt244.1 hd29.1 (by norm_num)) (imul_px (-23730353/10000000000) (23730353/10000000000) pt244.2 hd29.2 (by norm_num)) (by norm_num))
  have hs29r : (2022974651/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (448122931/2000000000) := sin_encl2 _ (2997/1024) (iadd (2022974651/10000000000) (448122931/2000000000) (imul_nn (426345723/2000000000) (2131860691/10000000000) pt244.2 hd29.1 (by norm_num)) (imul_nx (-27188491/2500000000) (27188491/2500000000) pt244.1 hd29.2 (by norm_num)) (by norm_num))
  have hc29 : (-391753861/400000000) ≤ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((29:ℕ)):ℝ)) ≤ (-2436445133/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc29r; exact hc29r
  have hs29 : (2022974651/10000000000) ≤ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((29:ℕ)):ℝ)) ≤ (448122931/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs29r; exact hs29r
  have hr29 : (-1473516231/10000000000) ≤ rr 29 σ t ∧ rr 29 σ t ≤ (-1428211023/10000000000) := imul_px (-1473516231/10000000000) (-1428211023/10000000000) hp29 hc29 (by norm_num)
  have hi29 : (296460061/10000000000) ≤ ii 29 σ t ∧ ii 29 σ t ≤ (337107801/10000000000) := imul_nn (296460061/10000000000) (337107801/10000000000) hp29 hs29 (by norm_num)
  have hS29 : (-19093553/2500000000) ≤ SR 29 σ t ∧ SR 29 σ t ≤ (285781297/2000000000) := SR_step 28 hS28 hr29 (by norm_num)
  have hI29 : (3781119827/10000000000) ≤ SI 29 σ t ∧ SI 29 σ t ≤ (2634434357/5000000000) := SI_step 28 hI28 hi29 (by norm_num)
  have hL30 := logb30
  have hp30 : (602891/4194304) ≤ (((30:ℕ)):ℝ)^(-σ) ∧ (((30:ℕ)):ℝ)^(-σ) ≤ (2476507/16777216) := rpow_mid 30 (by norm_num) rp248 rp249 h1 h2
  have hx30r : (194028107031626989823/4096000000000000000) ≤ t * Real.log (((30:ℕ)):ℝ) ∧ t * Real.log (((30:ℕ)):ℝ) ≤ (97059969680518657609/2048000000000000000) := imul_nn (194028107031626989823/4096000000000000000) (97059969680518657609/2048000000000000000) hT hL30 (by norm_num)
  have hx30 := ared 7 (3552131/1048576) (3575933/1048576) hx30r (by norm_num)
  have hd30 := dtrig _ (6961/2048) (11901/1048576) (by norm_num) hx30
  have hc30r : (-4849803311/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1928242669/2000000000) := cos_encl2 _ (6961/2048) (isub (-4849803311/5000000000) (-1928242669/2000000000) (imul_py (-4835360709/5000000000) (-9670098549/10000000000) pt247.1 hd30.1 (by norm_num)) (imul_nx (-7221301/2500000000) (7221301/2500000000) pt247.2 hd30.2 (by norm_num)) (by norm_num))
  have hs30r : (-663695899/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1217550263/5000000000) := sin_encl2 _ (6961/2048) (iadd (-663695899/2500000000) (-1217550263/5000000000) (imul_py (-2545024021/10000000000) (-2544860101/10000000000) pt247.2 hd30.1 (by norm_num)) (imul_nx (-4390383/400000000) (4390383/400000000) pt247.1 hd30.2 (by norm_num)) (by norm_num))
  have hc30 : (-4849803311/5000000000) ≤ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1928242669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc30r; exact hc30r
  have hs30 : (-663695899/2500000000) ≤ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((30:ℕ)):ℝ)) ≤ (-1217550263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs30r; exact hs30r
  have hr30 : (-715885869/5000000000) ≤ rr 30 σ t ∧ rr 30 σ t ≤ (-346458003/2500000000) := imul_px (-715885869/5000000000) (-346458003/2500000000) hp30 hc30 (by norm_num)
  have hi30 : (-391876111/10000000000) ≤ ii 30 σ t ∧ ii 30 σ t ≤ (-350022361/10000000000) := imul_px (-391876111/10000000000) (-350022361/10000000000) hp30 hs30 (by norm_num)
  have hS30 : (-30162919/200000000) ≤ SR 30 σ t ∧ SR 30 σ t ≤ (43074473/10000000000) := SR_step 29 hS29 hr30 (by norm_num)
  have hI30 : (847310929/2500000000) ≤ SI 30 σ t ∧ SI 30 σ t ≤ (4918846353/10000000000) := SI_step 29 hI29 hi30 (by norm_num)
  have hL31 := logb31
  have hp31 : (2366885/16777216) ≤ (((31:ℕ)):ℝ)^(-σ) ∧ (((31:ℕ)):ℝ)^(-σ) ≤ (2431249/16777216) := rpow_mid 31 (by norm_num) rp251 rp252 h1 h2
  have hx31r : (195898668054210100353/4096000000000000000) ≤ t * Real.log (((31:ℕ)):ℝ) ∧ t * Real.log (((31:ℕ)):ℝ) ≤ (3062365401700573493/64000000000000000) := imul_nn (195898668054210100353/4096000000000000000) (3062365401700573493/64000000000000000) hT hL31 (by norm_num)
  have hx31 := ared 7 (503909/131072) (506907/131072) hx31r (by norm_num)
  have hd31 := dtrig _ (7897/2048) (1499/131072) (by norm_num) hx31
  have hc31r : (-7630022673/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3739839763/5000000000) := cos_encl2 _ (7897/2048) (isub (-7630022673/10000000000) (-3739839763/5000000000) (imul_py (-3777549069/5000000000) (-7554604061/10000000000) pt250.1 hd31.1 (by norm_num)) (imul_nx (-14984907/2000000000) (14984907/2000000000) pt250.2 hd31.2 (by norm_num)) (by norm_num))
  have hs31r : (-3318888449/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6464541269/10000000000) := sin_encl2 _ (7897/2048) (iadd (-3318888449/5000000000) (-6464541269/10000000000) (imul_py (-3275686651/5000000000) (-1310188973/2000000000) pt250.2 hd31.1 (by norm_num)) (imul_nx (-21600899/2500000000) (21600899/2500000000) pt250.1 hd31.2 (by norm_num)) (by norm_num))
  have hc31 : (-7630022673/10000000000) ≤ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((31:ℕ)):ℝ)) ≤ (-3739839763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc31r; exact hc31r
  have hs31 : (-3318888449/5000000000) ≤ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((31:ℕ)):ℝ)) ≤ (-6464541269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs31r; exact hs31r
  have hr31 : (-1105695069/10000000000) ≤ rr 31 σ t ∧ rr 31 σ t ≤ (-131901661/1250000000) := imul_px (-1105695069/10000000000) (-131901661/1250000000) hp31 hc31 (by norm_num)
  have hi31 : (-96190503/1000000000) ≤ ii 31 σ t ∧ ii 31 σ t ≤ (-228000071/2500000000) := imul_px (-96190503/1000000000) (-228000071/2500000000) hp31 hs31 (by norm_num)
  have hS31 : (-2613841019/10000000000) ≤ SR 31 σ t ∧ SR 31 σ t ≤ (-202427763/2000000000) := SR_step 30 hS30 hr31 (by norm_num)
  have hI31 : (1213669343/5000000000) ≤ SI 31 σ t ∧ SI 31 σ t ≤ (4006846069/10000000000) := SI_step 30 hI30 hi31 (by norm_num)
  have hL32 := logb32
  have hp32 : (2324415/16777216) ≤ (((32:ℕ)):ℝ)^(-σ) ∧ (((32:ℕ)):ℝ)^(-σ) ≤ (2388215/16777216) := rpow_mid 32 (by norm_num) rp254 rp255 h1 h2
  have hx32r : (197709836046961945613/4096000000000000000) ≤ t * Real.log (((32:ℕ)):ℝ) ∧ t * Real.log (((32:ℕ)):ℝ) ≤ (98901705458221549773/2048000000000000000) := imul_nn (197709836046961945613/4096000000000000000) (98901705458221549773/2048000000000000000) hT hL32 (by norm_num)
  have hx32 := ared 7 (4494931/1048576) (4519341/1048576) hx32r (by norm_num)
  have hd32 := dtrig _ (8803/2048) (12205/1048576) (by norm_num) hx32
  have hc32r : (-4129756387/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1958181517/5000000000) := cos_encl2 _ (8803/2048) (isub (-4129756387/10000000000) (-1958181517/5000000000) (imul_py (-4023195977/10000000000) (-1005730861/2500000000) pt253.1 hd32.1 (by norm_num)) (imul_nx (-10656041/1000000000) (10656041/1000000000) pt253.2 hd32.2 (by norm_num)) (by norm_num))
  have hs32r : (-368072849/400000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9107544319/10000000000) := sin_encl2 _ (8803/2048) (iadd (-368072849/400000000) (-9107544319/10000000000) (imul_py (-9154992853/10000000000) (-9154372691/10000000000) pt253.2 hd32.1 (by norm_num)) (imul_nx (-11707093/2500000000) (11707093/2500000000) pt253.1 hd32.2 (by norm_num)) (by norm_num))
  have hc32 : (-4129756387/10000000000) ≤ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((32:ℕ)):ℝ)) ≤ (-1958181517/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc32r; exact hc32r
  have hs32 : (-368072849/400000000) ≤ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((32:ℕ)):ℝ)) ≤ (-9107544319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs32r; exact hs32r
  have hr32 : (-587865481/10000000000) ≤ rr 32 σ t ∧ rr 32 σ t ≤ (-1695613/31250000) := imul_px (-587865481/10000000000) (-1695613/31250000) hp32 hc32 (by norm_num)
  have hi32 : (-1309867351/10000000000) ≤ ii 32 σ t ∧ ii 32 σ t ≤ (-1261813201/10000000000) := imul_px (-1309867351/10000000000) (-1261813201/10000000000) hp32 hs32 (by norm_num)
  have hS32 : (-6403413/20000000) ≤ SR 32 σ t ∧ SR 32 σ t ≤ (-62189399/400000000) := SR_step 31 hS31 hr32 (by norm_num)
  have hI32 : (223494267/2000000000) ≤ SI 32 σ t ∧ SI 32 σ t ≤ (686258217/2500000000) := SI_step 31 hI31 hi32 (by norm_num)
  have hL33 := logb33
  have hp33 : (1141989/8388608) ≤ (((33:ℕ)):ℝ)^(-σ) ∧ (((33:ℕ)):ℝ)^(-σ) ≤ (2347233/16777216) := rpow_mid 33 (by norm_num) rp257 rp258 h1 h2
  have hx33r : (49866316714731051001/1024000000000000000) ≤ t * Real.log (((33:ℕ)):ℝ) ∧ t * Real.log (((33:ℕ)):ℝ) ≤ (99779836281594708671/2048000000000000000) := imul_nn (49866316714731051001/1024000000000000000) (99779836281594708671/2048000000000000000) hT hL33 (by norm_num)
  have hx33 := ared 7 (4943815/1048576) (4968505/1048576) hx33r (by norm_num)
  have hd33 := dtrig _ (605/128) (12345/1048576) (by norm_num) hx33
  have hc33r : (24001357/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (259449721/10000000000) := cos_encl2 _ (605/128) (isub (24001357/10000000000) (259449721/10000000000) (imul_nn (141720627/10000000000) (141730451/10000000000) pt256.1 hd33.1 (by norm_num)) (imul_nx (-11771927/1000000000) (11771927/1000000000) pt256.2 hd33.2 (by norm_num)) (by norm_num))
  have hs33r : (-10000664183/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9996634003/10000000000) := sin_encl2 _ (605/128) (iadd (-10000664183/10000000000) (-9996634003/10000000000) (imul_py (-4999497787/5000000000) (-2499575653/2500000000) pt256.2 hd33.1 (by norm_num)) (imul_px (-1668609/10000000000) (1668609/10000000000) pt256.1 hd33.2 (by norm_num)) (by norm_num))
  have hc33 : (24001357/10000000000) ≤ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((33:ℕ)):ℝ)) ≤ (259449721/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc33r; exact hc33r
  have hs33 : (-10000664183/10000000000) ≤ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((33:ℕ)):ℝ)) ≤ (-9996634003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs33r; exact hs33r
  have hr33 : (3267441/10000000000) ≤ rr 33 σ t ∧ rr 33 σ t ≤ (3629857/1000000000) := imul_nn (3267441/10000000000) (3629857/1000000000) hp33 hc33 (by norm_num)
  have hi33 : (-279830563/2000000000) ≤ ii 33 σ t ∧ ii 33 σ t ≤ (-1360898741/10000000000) := imul_px (-279830563/2000000000) (-1360898741/10000000000) hp33 hs33 (by norm_num)
  have hS33 : (-3198439059/10000000000) ≤ SR 33 σ t ∧ SR 33 σ t ≤ (-303687281/2000000000) := SR_step 32 hS32 hr33 (by norm_num)
  have hI33 : (-7042037/250000000) ≤ SI 33 σ t ∧ SI 33 σ t ≤ (1384134127/10000000000) := SI_step 32 hI32 hi33 (by norm_num)
  have e1 := imul_nx (326226571/5000000000) (1399317089/10000000000) hM hS33 (by norm_num)
  have e2 := imul_px (-78499457/200000000) (4821659617/2500000000) hT hI33 (by norm_num)
  have e3 := icmul (107825553/10000000000) (119785281/1000000000) (((33:ℕ)):ℝ) (by positivity) hr33 (by norm_num)
  have hPR : (-632938831/2000000000) ≤ PRe 33 σ t ∧ PRe 33 σ t ≤ (21883808367/10000000000) := iadd (-632938831/2000000000) (21883808367/10000000000) (iadd (-818129927/2500000000) (20685955557/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-44567312221/10000000000) (-10574004101/5000000000) hT hS33 (by norm_num)
  have f2 := imul_nx (-605558681/10000000000) (1925557/156250000) hM hI33 (by norm_num)
  have f3 := icmul (-9234408579/2000000000) (-44909658453/10000000000) (((33:ℕ)):ℝ) (by positivity) hi33 (by norm_num)
  have hPI : (27388823/1250000000) ≤ PIm 33 σ t ∧ PIm 33 σ t ≤ (12814796687/5000000000) := isub (27388823/1250000000) (12814796687/5000000000) (isub (-44690547869/10000000000) (-20542449521/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-25409/16000000) (-701989/5000000000) hM hr33 (by norm_num)
  have u2 := imul_px (-19495910099/10000000000) (-758156157/400000000) hT hi33 (by norm_num)
  have hY := iadd (-4877947681/2500000000) (-18955307903/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11376813/2500000000) (126446813/2500000000) hT hr33 (by norm_num)
  have v2 := imul_nx (584761177/10000000000) (612129357/10000000000) hM hi33 (by norm_num)
  have hYI := isub (-113324421/2000000000) (-3158957/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-77763261509/400000000) (-1942166834473/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2176170349/1250000000) (19594802857/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7056737979/10000000000) (-317295777/5000000000) hw hr33 (by norm_num)
  have g2 := imul_px (-1370806179/5000000000) (-236923799/1000000000) hwi hi33 (by norm_num)
  have hZ := iadd (-9798350337/10000000000) (-375478693/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2844203/5000000000) (71126333/10000000000) hwi hr33 (by norm_num)
  have g4 := imul_nx (16519327499/625000000) (27200671561/1000000000) hw hi33 (by norm_num)
  have hZI := isub (-68000256801/2500000000) (-264238113651/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6288216487/10000000000) ≤ PRe2 33 σ t ∧ PRe2 33 σ t ≤ (31632118301/10000000000) := PRe2_encl 33 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-85654747/2000000000) ≤ PIm2 33 σ t ∧ PIm2 33 σ t ≤ (1577852279/625000000) := PIm2_encl 33 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6288216487/10000000000)^2 ≤ PRe2 33 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 33 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 33 σ t (9/16) (73/128) (28537/2048) (2347233/16777216) (6288216487/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp33.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (14255/1024) ≤ t) (h4 : t ≤ (57047/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14255/1024) ≤ t ∧ t ≤ (57047/4096) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp259 rp260 h1 h2
  have hx2r : (988081305886874457/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19770983604726948599/2048000000000000000) := imul_nn (988081305886874457/102400000000000000) (19770983604726948599/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (882301/262144) (883587/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3449/1024) (643/262144) (by norm_num) hx2
  have hc2r : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9738883777/10000000000) := cos_encl2 _ (3449/1024) (isub (-2437483289/2500000000) (-9738883777/10000000000) (imul_py (-2436105781/2500000000) (-9744393809/10000000000) pt140.1 hd2.1 (by norm_num)) (imul_nx (-344377/625000000) (344377/625000000) pt140.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222470491/10000000000) := sin_encl2 _ (3449/1024) (iadd (-1135140237/5000000000) (-2222470491/10000000000) (imul_py (-1123189431/5000000000) (-2246372103/10000000000) pt140.2 hd2.1 (by norm_num)) (imul_nx (-5975403/2500000000) (5975403/2500000000) pt140.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2437483289/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9738883777/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1135140237/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2222470491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-164157439/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1304686317/2000000000) := imul_px (-164157439/250000000) (-1304686317/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-764484069/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1488685411/10000000000) := imul_px (-764484069/5000000000) (-1488685411/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (85842561/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (695313683/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-764484069/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1488685411/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp261 rp262 h1 h2
  have hx3r : (1566071817495062239/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62672535231700385953/4096000000000000000) := imul_nn (1566071817495062239/102400000000000000) (62672535231700385953/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2859779/1048576) (2867453/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5593/2048) (3837/1048576) (by norm_num) hx3
  have hc3r : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4577001953/5000000000) := cos_encl2 _ (5593/2048) (isub (-57395501/62500000) (-4577001953/5000000000) (imul_py (-4584336363/5000000000) (-458430567/500000000) pt143.1 hd3.1 (by norm_num)) (imul_px (-7303717/5000000000) (7303717/5000000000) pt143.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4025472351/10000000000) := sin_encl2 _ (5593/2048) (iadd (3958344721/10000000000) (4025472351/10000000000) (imul_nn (997973793/2500000000) (39919219/100000000) pt143.2 hd3.1 (by norm_num)) (imul_nx (-33550451/10000000000) (33550451/10000000000) pt143.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-57395501/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4577001953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3958344721/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4025472351/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2453916353/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1212593493/2500000000) := imul_px (-2453916353/5000000000) (-1212593493/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2097383003/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (134458661/625000000) := imul_nn (2097383003/10000000000) (134458661/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-737065133/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1373805557/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (113682973/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (132530633/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp263 rp264 h1 h2
  have hx4r : (1976162611775074629/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3954196720942856833/204800000000000000) := imul_nn (1976162611775074629/102400000000000000) (3954196720942856833/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (470711/1048576) (480585/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (929/2048) (4937/1048576) (by norm_num) hx4
  have hc4r : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9009328243/10000000000) := cos_encl2 _ (929/2048) (isub (71743709/80000000) (9009328243/10000000000) (imul_nn (4494298059/5000000000) (35954783/40000000) pt146.1 hd4.1 (by norm_num)) (imul_px (-20632493/10000000000) (20632493/10000000000) pt146.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4424483951/10000000000) := sin_encl2 _ (929/2048) (iadd (2169896301/5000000000) (4424483951/10000000000) (imul_nn (438211399/1000000000) (4382162563/10000000000) pt146.2 hd4.1 (by norm_num)) (imul_px (-10580347/2500000000) (10580347/2500000000) pt146.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (71743709/80000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9009328243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2169896301/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4424483951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2011860057/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4086299869/10000000000) := imul_nn (2011860057/5000000000) (4086299869/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1947165657/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2006783159/10000000000) := imul_nn (1947165657/10000000000) (2006783159/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (318698731/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (339061789/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1257790261/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (667359081/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp265 rp266 h1 h2
  have hx5r : (4588507488346959117/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9181360459067887453/409600000000000000) := imul_nn (4588507488346959117/204800000000000000) (9181360459067887453/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3727913/1048576) (3739095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1823/512) (5591/1048576) (by norm_num) hx5
  have hc5r : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-911332799/1000000000) := cos_encl2 _ (1823/512) (isub (-4578419757/5000000000) (-911332799/1000000000) (imul_py (-9135148681/10000000000) (-9135018823/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-21690833/10000000000) (21690833/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-803857407/2000000000) := sin_encl2 _ (1823/512) (iadd (-1029190491/2500000000) (-803857407/2000000000) (imul_py (-2034026707/5000000000) (-813599117/2000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-974171/200000000) (974171/200000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4578419757/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-911332799/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1029190491/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-803857407/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3656911461/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-449256991/1250000000) := imul_px (-3656911461/10000000000) (-449256991/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-822043129/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-39627517/250000000) := imul_px (-822043129/5000000000) (-39627517/250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1107321613/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-55097601/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (108936783/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (271083911/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp267 rp268 h1 h2
  have hx6r : (5108306246766521971/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20442900488220725083/819200000000000000) := imul_nn (5108306246766521971/204800000000000000) (20442900488220725083/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6389059/1048576) (6401725/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12491/2048) (6333/1048576) (by norm_num) hx6
  have hc6r : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9842133663/10000000000) := cos_encl2 _ (12491/2048) (isub (9819846131/10000000000) (9842133663/10000000000) (imul_nn (2457725061/2500000000) (196621591/200000000) pt152.1 hd6.1 (by norm_num)) (imul_nx (-11054113/10000000000) (11054113/10000000000) pt152.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1770856983/10000000000) := sin_encl2 _ (12491/2048) (iadd (-944821163/5000000000) (-1770856983/10000000000) (imul_py (-915133173/5000000000) (-1830232963/10000000000) pt152.2 hd6.1 (by norm_num)) (imul_px (-2968799/500000000) (2968799/500000000) pt152.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9819846131/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9842133663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-944821163/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1770856983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1742632381/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1771210149/5000000000) := imul_nn (1742632381/5000000000) (1771210149/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-34006383/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-628513457/10000000000) := imul_px (-34006383/500000000) (-628513457/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2377943149/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1330429341/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (47841651/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (455822187/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp269 rp270 h1 h2
  have hx7r : (5547789834954034529/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27752084068302317397/1024000000000000000) := imul_nn (5547789834954034529/204800000000000000) (27752084068302317397/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2050905/1048576) (2064551/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4019/2048) (6823/1048576) (by norm_num) hx7
  have hc7r : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3756509353/10000000000) := cos_encl2 _ (4019/2048) (isub (-3876876723/10000000000) (-3756509353/10000000000) (imul_py (-3816733439/10000000000) (-3816652637/10000000000) pt155.1 hd7.1 (by norm_num)) (imul_px (-15035821/2500000000) (15035821/2500000000) pt155.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4633903981/5000000000) := sin_encl2 _ (4019/2048) (iadd (9217941929/10000000000) (4633903981/5000000000) (imul_nn (2310694277/2500000000) (9242972783/10000000000) pt155.2 hd7.1 (by norm_num)) (imul_nx (-24835179/10000000000) (24835179/10000000000) pt155.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3876876723/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3756509353/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9217941929/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4633903981/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1277945109/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-304896189/2500000000) := imul_px (-1277945109/10000000000) (-304896189/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (598537653/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (610994401/2000000000) := imul_nn (598537653/2000000000) (610994401/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (27499951/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (720636963/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3184054869/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (219424637/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp271 rp272 h1 h2
  have hx8r : (5928487835326546751/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118625901628260433169/4096000000000000000) := imul_nn (5928487835326546751/204800000000000000) (118625901628260433169/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (500025/131072) (501831/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7827/2048) (903/131072) (by norm_num) hx8
  have hc8r : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-773105163/1000000000) := cos_encl2 _ (7827/2048) (isub (-390894767/500000000) (-773105163/1000000000) (imul_py (-7774565737/10000000000) (-7774381233/10000000000) pt158.1 hd8.1 (by norm_num)) (imul_nx (-43329603/10000000000) (43329603/10000000000) pt158.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6235655323/10000000000) := sin_encl2 _ (7827/2048) (iadd (-6342927887/10000000000) (-6235655323/10000000000) (imul_py (-3144683117/5000000000) (-393076061/625000000) pt158.2 hd8.1 (by norm_num)) (imul_nx (-53561653/10000000000) (53561653/10000000000) pt158.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-390894767/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-773105163/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-6342927887/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6235655323/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-597016793/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-464696531/2000000000) := imul_px (-597016793/2500000000) (-464696531/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-484380297/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1874057719/10000000000) := imul_px (-484380297/2500000000) (-1874057719/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-322017283/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-882208729/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1246533681/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1636736473/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp273 rp274 h1 h2
  have hx9r : (1566071817495723671/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (125345070463350171217/4096000000000000000) := imul_nn (1566071817495723671/51200000000000000) (125345070463350171217/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2859779/524288) (2867453/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5593/1024) (3837/524288) (by norm_num) hx9
  have hc9r : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6866484223/10000000000) := cos_encl2 _ (5593/1024) (isub (3379578573/5000000000) (6866484223/10000000000) (imul_nn (3406364729/5000000000) (6812911911/10000000000) pt161.1 hd9.1 (by norm_num)) (imul_nx (-6696539/1250000000) (6696539/1250000000) pt161.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3635034389/5000000000) := sin_encl2 _ (5593/1024) (iadd (-3684992681/5000000000) (-3635034389/5000000000) (imul_py (-228753909/312500000) (-1829982263/2500000000) pt161.2 hd9.1 (by norm_num)) (imul_px (-24930137/5000000000) (24930137/5000000000) pt161.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3379578573/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6866484223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-3684992681/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3635034389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (948835339/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (392236671/2000000000) := imul_nn (948835339/5000000000) (392236671/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2104991747/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2041111939/10000000000) := imul_px (-2104991747/10000000000) (-2041111939/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (304800773/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (539487313/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-429229033/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-202187733/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp275 rp276 h1 h2
  have hx10r : (656467010012335661/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65677785900041114043/2048000000000000000) := imul_nn (656467010012335661/20480000000000000) (65677785900041114043/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (668681/1048576) (685047/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (661/1024) (8183/1048576) (by norm_num) hx10
  have hc10r : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (502180773/625000000) := cos_encl2 _ (661/1024) (isub (7940751751/10000000000) (502180773/625000000) (imul_nn (199692511/250000000) (7987943679/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-46948689/10000000000) (46948689/10000000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519594697/2500000000) := sin_encl2 _ (661/1024) (iadd (5953521097/10000000000) (1519594697/2500000000) (imul_nn (3007929173/5000000000) (6016041539/10000000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-62337249/10000000000) (62337249/10000000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7940751751/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (502180773/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5953521097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519594697/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1048833097/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (540266161/2500000000) := imul_nn (1048833097/5000000000) (540266161/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (98294377/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (817420377/5000000000) := imul_nn (98294377/625000000) (817420377/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (135363387/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (324003927/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (357125983/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (153808161/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp277 rp278 h1 h2
  have hx11r : (3418199711372742167/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136792731627379556361/4096000000000000000) := imul_nn (3418199711372742167/102400000000000000) (136792731627379556361/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (64375/32768) (64905/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (505/256) (265/32768) (by norm_num) hx11
  have hc11r : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3836750843/10000000000) := cos_encl2 _ (505/256) (isub (-1992868331/5000000000) (-3836750843/10000000000) (imul_py (-782261541/2000000000) (-19555899/50000000) pt167.1 hd11.1 (by norm_num)) (imul_px (-74428957/10000000000) (74428957/10000000000) pt167.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288593203/312500000) := sin_encl2 _ (505/256) (iadd (1834283761/2000000000) (288593203/312500000) (imul_nn (920305017/1000000000) (9203351131/10000000000) pt167.2 hd11.1 (by norm_num)) (imul_nx (-6326273/2000000000) (6326273/2000000000) pt167.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1992868331/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-3836750843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1834283761/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (288593203/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1015288783/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-959197773/10000000000) := imul_px (-1015288783/10000000000) (-959197773/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1146439377/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1176215959/5000000000) := imul_nn (1146439377/5000000000) (1176215959/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1691978957/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2280841497/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (18794567/62500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1791448603/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp279 rp280 h1 h2
  have hx12r : (7084468858542916613/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141756469650506978971/4096000000000000000) := imul_nn (7084468858542916613/204800000000000000) (141756469650506978971/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1665245/524288) (1674019/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3261/1024) (4387/524288) (by norm_num) hx12
  have hc12r : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9986821203/10000000000) := cos_encl2 _ (3261/1024) (isub (-2498590273/2500000000) (-9986821203/10000000000) (imul_py (-4995383013/5000000000) (-9990416269/10000000000) pt170.1 hd12.1 (by norm_num)) (imul_nx (-1797533/5000000000) (1797533/5000000000) pt170.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-10813473/312500000) := sin_encl2 _ (3261/1024) (iadd (-32077651/625000000) (-10813473/312500000) (imul_py (-429644297/10000000000) (-85925851/2000000000) pt170.2 hd12.1 (by norm_num)) (imul_nx (-83598119/10000000000) (83598119/10000000000) pt170.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2498590273/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9986821203/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-32077651/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-10813473/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2422616951/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-474848811/2000000000) := imul_px (-2422616951/10000000000) (-474848811/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (-124409131/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-82264651/10000000000) := imul_px (-124409131/10000000000) (-82264651/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-365318997/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-46701279/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2882721589/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (700126511/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp281 rp282 h1 h2
  have hx13r : (7312670618120167749/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14632266599515924421/409600000000000000) := imul_nn (7312670618120167749/204800000000000000) (14632266599515924421/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4498673/1048576) (4516623/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2201/512) (8975/1048576) (by norm_num) hx13
  have hc13r : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3940201611/10000000000) := cos_encl2 _ (2201/512) (isub (-4097101753/10000000000) (-3940201611/10000000000) (imul_py (-2009362643/5000000000) (-2009289039/5000000000) pt173.1 hd13.1 (by norm_num)) (imul_nx (-78376467/10000000000) (78376467/10000000000) pt173.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9122223609/10000000000) := sin_encl2 _ (2201/512) (iadd (-1838270679/2000000000) (-9122223609/10000000000) (imul_py (-9156956213/10000000000) (-9156620791/10000000000) pt173.2 hd13.1 (by norm_num)) (imul_nx (-17198591/5000000000) (17198591/5000000000) pt173.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4097101753/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3940201611/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1838270679/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9122223609/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-237203557/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-894375029/10000000000) := imul_px (-237203557/2500000000) (-894375029/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-212855023/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-64707103/312500000) := imul_px (-212855023/1000000000) (-64707103/312500000) hp13 hs13 (by norm_num)
  have hS13 : (-839726111/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-987777587/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (754171359/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1430005259/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp283 rp284 h1 h2
  have hx14r : (94049405584130329/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18818787935326577893/512000000000000000) := imul_nn (94049405584130329/2560000000000000) (18818787935326577893/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2790323/524288) (2799693/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (5459/1024) (4685/524288) (by norm_num) hx14
  have hc14r : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1468070931/2500000000) := cos_encl2 _ (5459/1024) (isub (2863229279/5000000000) (1468070931/2500000000) (imul_nn (5799255367/10000000000) (1159897383/2000000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-72796809/10000000000) (72796809/10000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-505898811/625000000) := sin_encl2 _ (5459/1024) (iadd (-8198353831/10000000000) (-505898811/625000000) (imul_py (-8146530031/10000000000) (-1018275597/1250000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-259119/50000000) (259119/50000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2863229279/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1468070931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8198353831/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-505898811/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (311329723/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (651817727/5000000000) := imul_nn (311329723/2500000000) (651817727/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1820018449/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-176026517/1000000000) := imul_px (-1820018449/10000000000) (-176026517/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-43413333/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (315857867/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-106584709/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-330259911/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp285 rp286 h1 h2
  have hx15r : (7720651123339723621/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (603461483680971773/16000000000000000) := imul_nn (7720651123339723621/204800000000000000) (603461483680971773/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6587743/1048576) (6606497/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12885/2048) (9377/1048576) (by norm_num) hx15
  have hc15r : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000198949/5000000000) := cos_encl2 _ (12885/2048) (isub (9998510277/10000000000) (5000198949/5000000000) (imul_nn (1249906771/1250000000) (9999654007/10000000000) pt179.1 hd15.1 (by norm_num)) (imul_px (-743891/10000000000) (743891/10000000000) pt179.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (172607979/10000000000) := sin_encl2 _ (12885/2048) (iadd (-6241243/10000000000) (172607979/10000000000) (imul_nn (10397713/1250000000) (10398129/1250000000) pt179.2 hd15.1 (by norm_num)) (imul_px (-89422947/10000000000) (89422947/10000000000) pt179.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9998510277/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5000198949/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6241243/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (172607979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2089330987/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (85376441/400000000) := imul_nn (2089330987/10000000000) (85376441/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-266417/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (9210043/2500000000) := imul_px (-266417/2000000000) (9210043/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1655197657/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (612567223/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-42687167/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-293419739/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp287 rp288 h1 h2
  have hx16r : (3952325223551469271/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39541967209415960943/1024000000000000000) := imul_nn (3952325223551469271/102400000000000000) (39541967209415960943/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (940969/1048576) (960599/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1857/2048) (9815/1048576) (by norm_num) hx16
  have hc16r : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1247377689/2000000000) := cos_encl2 _ (1857/2048) (isub (6089193947/10000000000) (1247377689/2000000000) (imul_nn (3081453099/5000000000) (3081588097/5000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-73712251/10000000000) (73712251/10000000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7932666037/10000000000) := sin_encl2 _ (1857/2048) (iadd (7816942529/10000000000) (7932666037/10000000000) (imul_nn (787463179/1000000000) (984372097/1250000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-57689261/10000000000) (57689261/10000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6089193947/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1247377689/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7816942529/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7932666037/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (306455691/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (256610027/2000000000) := imul_nn (306455691/2500000000) (256610027/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (786818927/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1631904807/10000000000) := imul_nn (786818927/5000000000) (1631904807/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2881020421/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3733319027/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (506458679/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (334621267/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp289 rp290 h1 h2
  have hx17r : (2019372810975397969/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161626321638426011217/4096000000000000000) := imul_nn (2019372810975397969/51200000000000000) (161626321638426011217/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1826101/1048576) (1845963/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1793/1024) (9931/1048576) (by norm_num) hx17
  have hc17r : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1698812383/10000000000) := cos_encl2 _ (1793/1024) (isub (-235655641/1250000000) (-1698812383/10000000000) (imul_py (-1792068943/10000000000) (-223998571/1250000000) pt185.1 hd17.1 (by norm_num)) (imul_px (-18635237/2000000000) (18635237/2000000000) pt185.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (985508667/1000000000) := sin_encl2 _ (1793/1024) (iadd (9820700281/10000000000) (985508667/1000000000) (imul_nn (4918836429/5000000000) (9838114093/10000000000) pt185.2 hd17.1 (by norm_num)) (imul_nx (-16972577/10000000000) (16972577/10000000000) pt185.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-235655641/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1698812383/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9820700281/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (985508667/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-93662929/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-330211177/10000000000) := imul_px (-93662929/2500000000) (-330211177/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1908924747/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (391697087/2000000000) := imul_nn (1908924747/10000000000) (391697087/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (501273741/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (68062157/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1207691713/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3296970503/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp291 rp292 h1 h2
  have hx18r : (1030056235219910453/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8244351883637679091/204800000000000000) := imul_nn (1030056235219910453/25600000000000000) (8244351883637679091/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1330239/524288) (1340353/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (163/64) (5057/524288) (by norm_num) hx18
  have hc18r : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4114320411/5000000000) := cos_encl2 _ (163/64) (isub (-8337108339/10000000000) (-4114320411/5000000000) (imul_py (-1656613447/2000000000) (-4141340963/5000000000) pt188.1 hd18.1 (by norm_num)) (imul_px (-3377569/625000000) (3377569/625000000) pt188.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2841321543/5000000000) := sin_encl2 _ (163/64) (iadd (5522594437/10000000000) (2841321543/5000000000) (imul_nn (43769441/78125000) (224109963/400000000) pt188.2 hd18.1 (by norm_num)) (imul_nx (-79894011/10000000000) (79894011/10000000000) pt188.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-8337108339/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4114320411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (5522594437/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2841321543/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-8018409/50000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1547474151/10000000000) := imul_px (-8018409/50000000) (-1547474151/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1038576397/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (273270747/2500000000) := imul_nn (1038576397/10000000000) (273270747/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (180537381/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1855633699/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3453959823/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (4390053491/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp293 rp294 h1 h2
  have hx19r : (8394595529600837649/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20996426305569877099/512000000000000000) := imul_nn (8394595529600837649/204800000000000000) (20996426305569877099/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1724943/524288) (1735153/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3379/1024) (5105/524288) (by norm_num) hx19
  have hc19r : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4929648269/5000000000) := cos_encl2 _ (3379/1024) (isub (-197808931/200000000) (-4929648269/5000000000) (imul_py (-1234388201/1250000000) (-246865937/250000000) pt191.1 hd19.1 (by norm_num)) (imul_nx (-7670471/5000000000) (7670471/5000000000) pt191.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1479299501/10000000000) := sin_encl2 _ (3379/1024) (iadd (-167168229/1000000000) (-1479299501/10000000000) (imul_py (-19694103/125000000) (-1575453551/10000000000) pt191.2 hd19.1 (by norm_num)) (imul_nx (-1923081/200000000) (1923081/200000000) pt191.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-197808931/200000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4929648269/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-167168229/1000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1479299501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1844705767/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1797075041/10000000000) := imul_px (-1844705767/10000000000) (-1797075041/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-62358397/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-6740877/250000000) := imul_px (-62358397/2000000000) (-6740877/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-471009431/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (29279329/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1571083919/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (4120418411/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp295 rp296 h1 h2
  have hx20r : (8540832711899742699/204800000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (170897539009485638689/4096000000000000000) := imul_nn (8540832711899742699/204800000000000000) (170897539009485638689/4096000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4198675/1048576) (4219629/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8221/2048) (10477/1048576) (by norm_num) hx20
  have hc20r : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6351764969/10000000000) := cos_encl2 _ (8221/2048) (isub (-1301030857/2000000000) (-6351764969/10000000000) (imul_py (-257144803/400000000) (-6428299179/10000000000) pt194.1 hd20.1 (by norm_num)) (imul_nx (-7653421/1000000000) (7653421/1000000000) pt194.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7595205251/10000000000) := sin_encl2 _ (8221/2048) (iadd (-3862026297/5000000000) (-7595205251/10000000000) (imul_py (-7659820099/10000000000) (-3829718873/5000000000) pt194.2 hd20.1 (by norm_num)) (imul_nx (-12846499/2000000000) (12846499/2000000000) pt194.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1301030857/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6351764969/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-3862026297/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7595205251/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-589161373/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-224784391/2000000000) := imul_px (-589161373/5000000000) (-224784391/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-139911007/1000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-671972119/5000000000) := imul_px (-139911007/1000000000) (-671972119/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-265042701/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1065363297/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (217882221/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2776474173/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp297 rp298 h1 h2
  have hx21r : (8679933469946793331/204800000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (1085505446905370519/25600000000000000) := imul_nn (8679933469946793331/204800000000000000) (1085505446905370519/25600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (613845/131072) (616491/131072) hx21r (by norm_num)
  have hd21 := dtrig _ (2403/512) (1323/131072) (by norm_num) hx21
  have hc21r : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-89356259/10000000000) := cos_encl2 _ (2403/512) (isub (-18200199/625000000) (-89356259/10000000000) (imul_py (-190284569/10000000000) (-95137437/5000000000) pt197.1 hd21.1 (by norm_num)) (imul_nx (-20183723/2000000000) (20183723/2000000000) pt197.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-999575943/1000000000) := sin_encl2 _ (2403/512) (iadd (-100001101/100000000) (-999575943/1000000000) (imul_py (-4999094713/5000000000) (-1249710013/1250000000) pt197.2 hd21.1 (by norm_num)) (imul_nx (-960337/5000000000) (960337/5000000000) pt197.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-18200199/625000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-89356259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-100001101/100000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-999575943/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-51300117/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-1921439/1250000000) := imul_px (-51300117/10000000000) (-1921439/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-440419993/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-429880191/2500000000) := imul_px (-440419993/2500000000) (-429880191/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-86865669/400000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1080734809/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-4655551/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1056953409/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (455934997/10000000000) (116640913/1250000000) hM hS21 (by norm_num)
  have e2 := imul_px (-51872113/2000000000) (14720708283/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-1077302457/10000000000) (-40350219/1250000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (-35229121/400000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (3066206767/2000000000) := iadd (-35229121/400000000) (3066206767/2000000000) (iadd (6142951/312500000) (15653835587/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-15122759459/5000000000) (-15044799513/10000000000) hT hS21 (by norm_num)
  have f2 := imul_nx (-113539917/2500000000) (8001729/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-9248819853/2500000000) (-9027484011/2500000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (5856415397/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (22404639567/10000000000) := isub (5856415397/10000000000) (22404639567/10000000000) (isub (-30253520647/10000000000) (-2918127969/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (810607/1250000000) (1102151/500000000) hM hr21 (by norm_num)
  have u2 := imul_px (-24535780607/10000000000) (-5984318479/2500000000) hT hi21 (by norm_num)
  have hY := iadd (-24529295751/10000000000) (-1494701931/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-714481879/10000000000) (-213985257/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (362711411/5000000000) (756971863/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-735726871/5000000000) (-939408079/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1942233973147/10000000000) (-194032013893/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19576263427/10000000000) (5440425873/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (2982565429/10000000000) (9963683007/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-95842893/250000000) (-420772393/1250000000) hwi hi21 (by norm_num)
  have hZ := iadd (-851150291/10000000000) (6597503863/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-55818897/5000000000) (-7522919/2500000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (333642076769/10000000000) (42769933643/1250000000) hw hi21 (by norm_num)
  have hZI := isub (-171135553469/5000000000) (-66734433689/2000000000) g3 g4 (by norm_num)
  have hPR2 : (5536754921/5000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (13810931141/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4967900757/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (5454067633/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5536754921/5000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4967900757/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (73/128) (37/64) (57047/4096) (369447/2097152) (5536754921/5000000000) (4967900757/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (57047/4096) ≤ t) (h4 : t ≤ (28537/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (57047/4096) ≤ t ∧ t ≤ (28537/2048) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp259 rp260 h1 h2
  have hx2r : (19770983604675035829/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9890170545832259929/1024000000000000000) := imul_nn (19770983604675035829/2048000000000000000) (9890170545832259929/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3534345/1048576) (3539447/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1727/512) (2551/1048576) (by norm_num) hx2
  have hc2r : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-486386441/500000000) := cos_encl2 _ (1727/512) (isub (-973891909/1000000000) (-486386441/500000000) (imul_py (-4866669179/5000000000) (-608331847/625000000) pt209.1 hd2.1 (by norm_num)) (imul_nx (-1395183/2500000000) (1395183/2500000000) pt209.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2270245803/10000000000) := sin_encl2 _ (1727/512) (iadd (-2317611577/10000000000) (-2270245803/10000000000) (imul_py (-458786417/2000000000) (-458785059/2000000000) pt209.2 hd2.1 (by norm_num)) (imul_nx (-5919873/2500000000) (5919873/2500000000) pt209.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-973891909/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-486386441/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-2317611577/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2270245803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3279439953/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-325797981/500000000) := imul_px (-3279439953/5000000000) (-325797981/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-312168853/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-38017173/250000000) := imul_px (-312168853/2000000000) (-38017173/250000000) hp2 hs2 (by norm_num)
  have hS2 : (1720560047/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (174202019/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-312168853/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-38017173/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp261 rp262 h1 h2
  have hx3r : (31336267615798251683/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31351098881747224463/2048000000000000000) := imul_nn (31336267615798251683/2048000000000000000) (31351098881747224463/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (716843/262144) (718805/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (701/256) (981/262144) (by norm_num) hx3
  have hc3r : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4591456453/5000000000) := cos_encl2 _ (701/256) (isub (-4606175597/5000000000) (-4591456453/5000000000) (imul_py (-2299416063/2500000000) (-1149699981/1250000000) pt210.1 hd3.1 (by norm_num)) (imul_px (-7343471/5000000000) (7343471/5000000000) pt210.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3959081729/10000000000) := sin_encl2 _ (701/256) (iadd (3890214917/10000000000) (3959081729/10000000000) (imul_nn (1962317291/5000000000) (245291379/625000000) pt210.2 hd3.1 (by norm_num)) (imul_nx (-6883933/2000000000) (6883933/2000000000) pt210.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4606175597/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4591456453/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3890214917/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3959081729/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2461684589/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4865691801/10000000000) := imul_px (-2461684589/5000000000) (-4865691801/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (257660437/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2115857347/10000000000) := imul_nn (257660437/1250000000) (2115857347/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-370562271/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1381651421/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (500439231/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (595170427/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp263 rp264 h1 h2
  have hx4r : (39541967209376598513/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1978034109165184943/102400000000000000) := imul_nn (39541967209376598513/2048000000000000000) (1978034109165184943/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (239923/524288) (244941/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (947/2048) (2509/524288) (by norm_num) hx4
  have hc4r : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2242795557/2500000000) := cos_encl2 _ (947/2048) (isub (8928383229/10000000000) (2242795557/2500000000) (imul_nn (8949731487/10000000000) (894983397/1000000000) pt211.1 hd4.1 (by norm_num)) (imul_px (-10674129/5000000000) (10674129/5000000000) pt211.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4503824269/10000000000) := sin_encl2 _ (947/2048) (iadd (276132103/625000000) (4503824269/10000000000) (imul_nn (4460943417/10000000000) (8921989/20000000) pt211.2 hd4.1 (by norm_num)) (imul_px (-42829769/10000000000) (42829769/10000000000) pt211.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8928383229/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2242795557/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (276132103/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4503824269/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (250372581/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4068998239/10000000000) := imul_nn (250372581/625000000) (4068998239/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (991153259/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (127673063/625000000) := imul_nn (991153259/5000000000) (127673063/625000000) hp4 hs4 (by norm_num)
  have hS4 : (630928053/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1343673409/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2482745749/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (527587887/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp265 rp266 h1 h2
  have hx5r : (91813604590574877849/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4592852970715730963/204800000000000000) := imul_nn (91813604590574877849/4096000000000000000) (4592852970715730963/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (233693/65536) (234403/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (3657/1024) (355/65536) (by norm_num) hx5
  have hc5r : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9068222883/10000000000) := cos_encl2 _ (3657/1024) (isub (-4556744531/5000000000) (-9068222883/10000000000) (imul_py (-9090922661/10000000000) (-2272697321/2500000000) pt212.1 hd5.1 (by norm_num)) (imul_nx (-22566401/10000000000) (22566401/10000000000) pt212.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-164665713/400000000) := sin_encl2 _ (3657/1024) (iadd (-2107596321/5000000000) (-164665713/400000000) (imul_py (-2082974147/5000000000) (-4165887173/10000000000) pt212.2 hd5.1 (by norm_num)) (imul_nx (-12311087/2500000000) (12311087/2500000000) pt212.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4556744531/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9068222883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2107596321/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-164665713/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1819799427/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-715253533/2000000000) := imul_px (-1819799427/5000000000) (-715253533/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1683395921/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1623495233/10000000000) := imul_px (-1683395921/10000000000) (-1623495233/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-557943321/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-888920847/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (199837457/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (507222101/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp267 rp268 h1 h2
  have hx6r : (102214502440999571687/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10226287994677280693/409600000000000000) := imul_nn (102214502440999571687/4096000000000000000) (10226287994677280693/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3200625/524288) (3207055/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12515/2048) (3215/524288) (by norm_num) hx6
  have hc6r : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931184327/5000000000) := cos_encl2 _ (12515/2048) (isub (9841151023/10000000000) (4931184327/5000000000) (imul_nn (9851667223/10000000000) (4925926227/5000000000) pt213.1 hd6.1 (by norm_num)) (imul_nx (-52581/50000000) (52581/50000000) pt213.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827245151/5000000000) := sin_encl2 _ (12515/2048) (iadd (-1775348147/10000000000) (-827245151/5000000000) (imul_py (-1714935347/10000000000) (-857451551/5000000000) pt213.2 hd6.1 (by norm_num)) (imul_px (-18879/3125000) (18879/3125000) pt213.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9841151023/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4931184327/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1775348147/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-827245151/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (698565261/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3549703357/10000000000) := imul_nn (698565261/2000000000) (3549703357/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-15974761/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-117442507/2000000000) := imul_px (-15974761/250000000) (-117442507/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2376939663/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (266078251/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (40089847/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (427231667/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp269 rp270 h1 h2
  have hx7r : (111008336273105158813/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13882609480904223387/512000000000000000) := imul_nn (111008336273105158813/4096000000000000000) (13882609480904223387/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (2064079/1048576) (2078001/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (4045/2048) (6961/1048576) (by norm_num) hx7
  have hc7r : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1936322671/5000000000) := cos_encl2 _ (4045/2048) (isub (-1997399133/5000000000) (-1936322671/5000000000) (imul_py (-786753029/2000000000) (-3933678463/10000000000) pt214.1 hd7.1 (by norm_num)) (imul_px (-61033121/10000000000) (61033121/10000000000) pt214.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2304972257/2500000000) := sin_encl2 _ (4045/2048) (iadd (9167457629/10000000000) (2304972257/2500000000) (imul_nn (1838714407/2000000000) (4596887311/5000000000) pt214.2 hd7.1 (by norm_num)) (imul_nx (-13057203/5000000000) (13057203/5000000000) pt214.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1997399133/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1936322671/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9167457629/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2304972257/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1316815899/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-251457871/2000000000) := imul_px (-1316815899/10000000000) (-251457871/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (18601863/62500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (75979409/250000000) := imul_nn (18601863/62500000) (75979409/250000000) hp7 hs7 (by norm_num)
  have hS7 : (265030941/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (280698631/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (784164367/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3466408027/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp271 rp272 h1 h2
  have hx8r : (118625901628156265347/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59341023274942906399/2048000000000000000) := imul_nn (118625901628156265347/4096000000000000000) (59341023274942906399/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (4014499/1048576) (4029021/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7855/2048) (7261/1048576) (by norm_num) hx8
  have hc8r : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7643386591/10000000000) := cos_encl2 _ (7855/2048) (isub (-7732137861/10000000000) (-7643386591/10000000000) (imul_py (-3843927193/5000000000) (-3843835033/5000000000) pt215.1 hd8.1 (by norm_num)) (imul_nx (-1771339/400000000) (1771339/400000000) pt215.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6341679151/10000000000) := sin_encl2 _ (7855/2048) (iadd (-161207589/250000000) (-6341679151/10000000000) (imul_py (-3197534009/5000000000) (-6394914693/10000000000) pt215.2 hd8.1 (by norm_num)) (imul_nx (-26617771/5000000000) (26617771/5000000000) pt215.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-7732137861/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7643386591/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-161207589/250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-6341679151/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-36904243/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-229713589/1000000000) := imul_px (-36904243/156250000) (-229713589/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-984854707/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-59560063/312500000) := imul_px (-984854707/5000000000) (-59560063/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-325436947/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-178728547/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (583474027/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1560486011/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp273 rp274 h1 h2
  have hx9r : (31336267615811486587/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62702197763469136607/2048000000000000000) := imul_nn (31336267615811486587/1024000000000000000) (62702197763469136607/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5734745/1048576) (5750439/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (701/128) (7847/1048576) (by norm_num) hx9
  have hc9r : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (55787463/80000000) := cos_encl2 _ (701/128) (isub (6865184447/10000000000) (55787463/80000000) (imul_nn (864901473/1250000000) (3459702769/5000000000) pt216.1 hd9.1 (by norm_num)) (imul_nx (-54027337/10000000000) (54027337/10000000000) pt216.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1433512277/2000000000) := sin_encl2 _ (701/128) (iadd (-7271326043/10000000000) (-1433512277/2000000000) (imul_py (-7219544793/10000000000) (-1443868527/2000000000) pt216.2 hd9.1 (by norm_num)) (imul_px (-1657/320000) (1657/320000) pt216.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (6865184447/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (55787463/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7271326043/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1433512277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (481859607/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1991729689/10000000000) := imul_nn (481859607/2500000000) (1991729689/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1038406493/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1006166211/5000000000) := imul_px (-1038406493/5000000000) (-1006166211/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (7821133/125000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (549043477/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-227466233/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-451846411/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp275 rp276 h1 h2
  have hx10r : (13135557179997794617/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32854435399398272853/1024000000000000000) := imul_nn (13135557179997794617/409600000000000000) (32854435399398272853/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (171259/262144) (175365/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (677/1024) (2053/262144) (by norm_num) hx10
  have hc10r : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (992632317/1250000000) := cos_encl2 _ (677/1024) (isub (7844642979/10000000000) (992632317/1250000000) (imul_nn (7892729731/10000000000) (986621473/1250000000) pt217.1 hd10.1 (by norm_num)) (imul_px (-1502711/312500000) (1502711/312500000) pt217.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (775241013/1250000000) := sin_encl2 _ (677/1024) (iadd (6078111027/10000000000) (775241013/1250000000) (imul_nn (767490677/1250000000) (1228022743/2000000000) pt217.2 hd10.1 (by norm_num)) (imul_px (-61814389/10000000000) (61814389/10000000000) pt217.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (7844642979/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (992632317/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (6078111027/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (775241013/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (41445553/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2135827097/10000000000) := imul_nn (41445553/200000000) (2135827097/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (401405573/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (834035289/5000000000) := imul_nn (401405573/2500000000) (834035289/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (269796829/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3233914051/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (8696967/125000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1216224167/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp277 rp278 h1 h2
  have hx11r : (68396365813637608699/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68428737399872568231/2048000000000000000) := imul_nn (68396365813637608699/2048000000000000000) (68428737399872568231/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (2076949/1048576) (2093803/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (4073/2048) (8427/1048576) (by norm_num) hx11
  have hc11r : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992755471/5000000000) := cos_encl2 _ (4073/2048) (isub (-206626871/500000000) (-1992755471/5000000000) (imul_py (-4059089723/10000000000) (-4058958639/10000000000) pt218.1 hd11.1 (by norm_num)) (imul_px (-73447697/10000000000) (73447697/10000000000) pt218.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (183435129/200000000) := sin_encl2 _ (4073/2048) (iadd (9106218641/10000000000) (183435129/200000000) (imul_nn (9138839977/10000000000) (4569567557/5000000000) pt218.2 hd11.1 (by norm_num)) (imul_nx (-4077667/1250000000) (4077667/1250000000) pt218.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-206626871/500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1992755471/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9106218641/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (183435129/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1052683417/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-996388187/10000000000) := imul_px (-1052683417/10000000000) (-996388187/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1138289271/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1168163157/5000000000) := imul_nn (1138289271/5000000000) (1168163157/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1645284873/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (279690733/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1486167951/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3552550481/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp279 rp280 h1 h2
  have hx12r : (141756469650402582961/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70911781065025639541/2048000000000000000) := imul_nn (141756469650402582961/4096000000000000000) (70911781065025639541/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3347467/1048576) (3364853/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6555/2048) (8693/1048576) (by norm_num) hx12
  have hc12r : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977307377/10000000000) := cos_encl2 _ (6555/2048) (isub (-1997488469/2000000000) (-9977307377/10000000000) (imul_py (-623909149/625000000) (-4991101669/5000000000) pt219.1 hd12.1 (by norm_num)) (imul_nx (-4895961/10000000000) (4895961/10000000000) pt219.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-50778707/1000000000) := sin_encl2 _ (6555/2048) (iadd (-42082737/625000000) (-50778707/1000000000) (imul_py (-590565579/10000000000) (-590545283/10000000000) pt219.2 hd12.1 (by norm_num)) (imul_nx (-82758213/10000000000) (82758213/10000000000) pt219.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997488469/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9977307377/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (-42082737/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-50778707/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1210469929/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-118599113/500000000) := imul_px (-1210469929/5000000000) (-118599113/500000000) hp12 hc12 (by norm_num)
  have hi12 : (-81606299/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-120720137/10000000000) := imul_px (-81606299/5000000000) (-120720137/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-155130997/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-33614099/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (351140413/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (428978793/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp281 rp282 h1 h2
  have hx13r : (146322665995054791153/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7319595981390536491/204800000000000000) := imul_nn (146322665995054791153/4096000000000000000) (7319595981390536491/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1129153/262144) (1133631/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8839/2048) (2239/262144) (by norm_num) hx13
  have hc13r : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1891364279/5000000000) := cos_encl2 _ (8839/2048) (isub (-4925551/12500000) (-1891364279/5000000000) (imul_py (-3861655107/10000000000) (-3861514251/10000000000) pt220.1 hd13.1 (by norm_num)) (imul_nx (-78785693/10000000000) (78785693/10000000000) pt220.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1148871977/1250000000) := sin_encl2 _ (8839/2048) (iadd (-4628638949/5000000000) (-1148871977/1250000000) (imul_py (-9224295087/10000000000) (-9223958627/10000000000) pt220.2 hd13.1 (by norm_num)) (imul_nx (-32982811/10000000000) (32982811/10000000000) pt220.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4925551/12500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1891364279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4628638949/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1148871977/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-456267201/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-429315337/5000000000) := imul_px (-456267201/5000000000) (-429315337/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-428763429/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1043116581/5000000000) := imul_px (-428763429/2000000000) (-1043116581/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1688189387/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-99308707/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (665306159/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (672798591/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp283 rp284 h1 h2
  have hx14r : (1881878793531351413/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9413847376907016203/256000000000000000) := imul_nn (1881878793531351413/51200000000000000) (9413847376907016203/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1399683/262144) (1404285/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10953/2048) (2301/262144) (by norm_num) hx14
  have hc14r : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (300424147/500000000) := cos_encl2 _ (10953/2048) (isub (5867000667/10000000000) (300424147/500000000) (imul_nn (593762743/1000000000) (5937856177/10000000000) pt221.1 hd14.1 (by norm_num)) (imul_nx (-70626763/10000000000) (70626763/10000000000) pt221.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1598760541/2000000000) := sin_encl2 _ (10953/2048) (iadd (-4049176573/5000000000) (-1598760541/2000000000) (imul_py (-804623291/1000000000) (-8045922941/10000000000) pt221.2 hd14.1 (by norm_num)) (imul_px (-13030059/2500000000) (13030059/2500000000) pt221.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (5867000667/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (300424147/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4049176573/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1598760541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (996783/7812500) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (333467853/2500000000) := imul_nn (996783/7812500) (333467853/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1797818493/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1738392661/10000000000) := imul_px (-1797818493/10000000000) (-1738392661/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-412307147/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (170392171/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-566256167/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-392795479/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp285 rp286 h1 h2
  have hx15r : (154486139822224206737/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (301873549175309683/8000000000000000) := imul_nn (154486139822224206737/4096000000000000000) (301873549175309683/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 6 (18063/1048576) (37233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (27/1024) (9585/1048576) (by norm_num) hx15
  have hc15r : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998933997/10000000000) := cos_encl2 _ (27/1024) (isub (4996848239/5000000000) (9998933997/10000000000) (imul_nn (624756651/625000000) (9996524059/10000000000) pt222.1 hd15.1 (by norm_num)) (imul_px (-1204969/5000000000) (1204969/5000000000) pt222.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71003847/2000000000) := sin_encl2 _ (27/1024) (iadd (172252399/10000000000) (71003847/2000000000) (imul_nn (263630309/10000000000) (10545653/400000000) pt222.2 hd15.1 (by norm_num)) (imul_px (-9137791/1000000000) (9137791/1000000000) pt222.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4996848239/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9998933997/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (172252399/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (71003847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (83533003/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2134098581/10000000000) := imul_nn (83533003/400000000) (2134098581/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (35994589/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (37886341/5000000000) := imul_nn (35994589/10000000000) (37886341/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (209502241/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2474882923/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-219303549/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-317022797/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp287 rp288 h1 h2
  have hx16r : (79083934418779609787/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19780341091645542753/512000000000000000) := imul_nn (79083934418779609787/2048000000000000000) (19780341091645542753/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (480293/524288) (489947/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1895/2048) (4827/524288) (by norm_num) hx16
  have hc16r : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6089549379/10000000000) := cos_encl2 _ (1895/2048) (isub (5942207561/10000000000) (6089549379/10000000000) (imul_nn (6015750983/10000000000) (6016005957/10000000000) pt223.1 hd16.1 (by norm_num)) (imul_px (-36771711/5000000000) (36771711/5000000000) pt223.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1005419809/1250000000) := sin_encl2 _ (1895/2048) (iadd (1983060983/2500000000) (1005419809/1250000000) (imul_nn (7987631927/10000000000) (7987970477/10000000000) pt223.2 hd16.1 (by norm_num)) (imul_px (-11077599/2000000000) (11077599/2000000000) pt223.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (5942207561/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6089549379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1983060983/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1005419809/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (598116381/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1252739603/10000000000) := imul_nn (598116381/5000000000) (1252739603/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (319369863/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1654676409/10000000000) := imul_nn (319369863/2000000000) (1654676409/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (287225069/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1863811263/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (50033157/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (334413403/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp289 rp290 h1 h2
  have hx17r : (40406580409580332493/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80851409199357776607/2048000000000000000) := imul_nn (40406580409580332493/1024000000000000000) (80851409199357776607/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (922975/524288) (933025/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3625/2048) (5025/524288) (by norm_num) hx17
  have hc17r : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-942520083/5000000000) := cos_encl2 _ (3625/2048) (isub (-518257031/2500000000) (-942520083/5000000000) (imul_py (-494769899/2500000000) (-989494347/5000000000) pt224.1 hd17.1 (by norm_num)) (imul_px (-5871783/625000000) (5871783/625000000) pt224.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (491058721/500000000) := sin_encl2 _ (3625/2048) (iadd (9782787509/10000000000) (491058721/500000000) (imul_nn (9801755853/10000000000) (2450551519/2500000000) pt224.2 hd17.1 (by norm_num)) (imul_nx (-2371043/1250000000) (2371043/1250000000) pt224.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-518257031/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-942520083/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9782787509/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (491058721/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-411969527/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-366409697/10000000000) := imul_px (-411969527/10000000000) (-366409697/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1901555351/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (487936527/2500000000) := imul_nn (1901555351/10000000000) (487936527/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2460281163/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3361212829/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2401886921/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (82234993/250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3155115/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (403397/2097152) := rpow_mid 18 (by norm_num) rp291 rp292 h1 h2
  have hx18r : (20610879709081105441/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4124126942755420061/102400000000000000) := imul_nn (20610879709081105441/512000000000000000) (4124126942755420061/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2680435/1048576) (2700685/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5255/2048) (10125/1048576) (by norm_num) hx18
  have hc18r : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1667058761/2000000000) := cos_encl2 _ (5255/2048) (isub (-1055102379/1250000000) (-1667058761/2000000000) (imul_py (-1048531493/1250000000) (-8387860893/10000000000) pt225.1 hd18.1 (by norm_num)) (imul_px (-3285443/625000000) (3285443/625000000) pt225.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2762502567/5000000000) := sin_encl2 _ (5255/2048) (iadd (670344777/1250000000) (2762502567/5000000000) (imul_nn (2721877389/5000000000) (1361002143/2500000000) pt225.2 hd18.1 (by norm_num)) (imul_nx (-40498281/5000000000) (40498281/5000000000) pt225.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1055102379/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1667058761/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (670344777/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (2762502567/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1623631037/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-783765629/5000000000) := imul_px (-1623631037/10000000000) (-783765629/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (40340707/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (106276059/1000000000) := imul_nn (40340707/400000000) (106276059/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (418325063/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1793681571/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (852601149/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (435216031/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3058019/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (97787/524288) := rpow_mid 19 (by norm_num) rp293 rp294 h1 h2
  have hx19r : (167971410444454221453/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10503181893562283429/256000000000000000) := imul_nn (167971410444454221453/4096000000000000000) (10503181893562283429/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (867573/262144) (872715/262144) hx19r (by norm_num)
  have hd19 := dtrig _ (3399/1024) (2571/262144) (by norm_num) hx19
  have hc19r : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9824638011/10000000000) := cos_encl2 _ (3399/1024) (isub (-1971958549/2000000000) (-9824638011/10000000000) (imul_py (-4921226031/5000000000) (-4920989347/5000000000) pt226.1 hd19.1 (by norm_num)) (imul_nx (-17340683/10000000000) (17340683/10000000000) pt226.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1671472897/10000000000) := sin_encl2 _ (3399/1024) (iadd (-932309669/5000000000) (-1671472897/10000000000) (imul_py (-442022159/2500000000) (-1768003599/10000000000) pt226.2 hd19.1 (by norm_num)) (imul_nx (-48265351/5000000000) (48265351/5000000000) pt226.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1971958549/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9824638011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-932309669/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1671472897/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-919494203/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1790757757/10000000000) := imul_px (-919494203/5000000000) (-1790757757/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-347777427/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-60932587/2000000000) := imul_px (-347777427/10000000000) (-60932587/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-25058457/250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1461907/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3062627169/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (32379979/80000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (742167/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3038971/16777216) := rpow_mid 20 (by norm_num) rp295 rp296 h1 h2
  have hx20r : (170897539009380786303/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85489211890435810319/2048000000000000000) := imul_nn (170897539009380786303/4096000000000000000) (85489211890435810319/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4219163/1048576) (4240101/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (8261/2048) (10469/1048576) (by norm_num) hx20
  have hc20r : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3099885013/5000000000) := cos_encl2 _ (8261/2048) (isub (-6355512289/10000000000) (-3099885013/5000000000) (imul_py (-3138898801/5000000000) (-6277484713/10000000000) pt227.1 hd20.1 (by norm_num)) (imul_nx (-77714687/10000000000) (77714687/10000000000) pt227.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1544168913/2000000000) := sin_encl2 _ (8261/2048) (iadd (-7846587789/10000000000) (-1544168913/2000000000) (imul_py (-3891955077/5000000000) (-38917611/50000000) pt227.2 hd20.1 (by norm_num)) (imul_nx (-12535527/2000000000) (12535527/2000000000) pt227.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-6355512289/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3099885013/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-7846587789/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1544168913/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-287804269/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-274256749/2500000000) := imul_px (-287804269/2500000000) (-274256749/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-1421305701/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1366175663/10000000000) := imul_px (-1421305701/10000000000) (-1366175663/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-538388839/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-547051591/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (410330367/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (167582607/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (2886101/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (369447/2097152) := rpow_mid 21 (by norm_num) rp297 rp298 h1 h2
  have hx21r : (173680871504754373607/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (543009605033368249/12800000000000000) := imul_nn (173680871504754373607/4096000000000000000) (543009605033368249/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1232925/262144) (1238243/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9653/2048) (2659/262144) (by norm_num) hx21
  have hc21r : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (111332009/10000000000) := cos_encl2 _ (9653/2048) (isub (-22883501/2500000000) (111332009/10000000000) (imul_nn (9898747/10000000000) (4949629/5000000000) pt228.1 hd21.1 (by norm_num)) (imul_nx (-101432751/10000000000) (101432751/10000000000) pt228.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999690129/5000000000) := sin_encl2 _ (9653/2048) (iadd (-1250011939/1250000000) (-4999690129/5000000000) (imul_py (-9999995101/10000000000) (-9999480669/10000000000) pt228.2 hd21.1 (by norm_num)) (imul_px (-100411/10000000000) (100411/10000000000) pt228.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-22883501/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (111332009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-1250011939/1250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4999690129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-3225037/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (9806461/5000000000) := imul_px (-3225037/2000000000) (9806461/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-880838701/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1720143637/10000000000) := imul_px (-880838701/5000000000) (-1720143637/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2169680541/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-53724513/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (-60177967/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (38447123/400000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (2809515/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (2878193/16777216) := rpow_mid 22 (by norm_num) rp299 rp300 h1 h2
  have hx22r : (176334698836678057531/4096000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (88209078491511861381/2048000000000000000) := imul_nn (176334698836678057531/4096000000000000000) (88209078491511861381/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5610847/1048576) (5632673/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (2745/512) (10913/1048576) (by norm_num) hx22
  have hc22r : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6126334133/10000000000) := cos_encl2 _ (2745/512) (isub (5960169281/10000000000) (6126334133/10000000000) (imul_nn (3021544029/5000000000) (1510853839/2500000000) pt229.1 hd22.1 (by norm_num)) (imul_nx (-82918777/10000000000) (82918777/10000000000) pt229.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-197598141/250000000) := sin_encl2 _ (2745/512) (iadd (-2007537547/2500000000) (-197598141/250000000) (imul_py (-3983626829/5000000000) (-796682217/1000000000) pt229.2 hd22.1 (by norm_num)) (imul_px (-6289653/1000000000) (6289653/1000000000) pt229.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (5960169281/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (6126334133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-2007537547/2500000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-197598141/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (998090803/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1050995113/10000000000) := imul_nn (998090803/10000000000) (1050995113/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1377601747/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-661796261/5000000000) := imul_px (-1377601747/10000000000) (-661796261/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-585794869/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-23495147/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1497957681/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-362414447/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1369117/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (21923/131072) := rpow_mid 23 (by norm_num) rp301 rp302 h1 h2
  have hx23r : (89435269268028183841/2048000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (89477598439995751239/2048000000000000000) := imul_nn (89435269268028183841/2048000000000000000) (89477598439995751239/2048000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (6260469/1048576) (6282507/1048576) hx23r (by norm_num)
  have hd23 := dtrig _ (12249/2048) (11019/1048576) (by norm_num) hx23
  have hc23r : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9578034649/10000000000) := cos_encl2 _ (12249/2048) (isub (594684411/625000000) (9578034649/10000000000) (imul_nn (9546229051/10000000000) (4773378087/5000000000) pt230.1 hd23.1 (by norm_num)) (imul_nx (-1251139/400000000) (1251139/400000000) pt230.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-575199091/2000000000) := sin_encl2 _ (12249/2048) (iadd (-307680469/1000000000) (-575199091/2000000000) (imul_py (-1488241123/5000000000) (-2976317899/10000000000) pt230.2 hd23.1 (by norm_num)) (imul_px (-25080611/2500000000) (25080611/2500000000) pt230.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (594684411/625000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (9578034649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-307680469/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-575199091/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1552949021/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (160201457/1000000000) := imul_nn (1552949021/10000000000) (160201457/1000000000) hp23 hc23 (by norm_num)
  have hi23 : (-257311971/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-469395431/10000000000) := imul_px (-257311971/5000000000) (-469395431/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (381359283/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1578519423/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2012581623/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-415904939/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (2671683/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (684713/4194304) := rpow_mid 24 (by norm_num) rp303 rp304 h1 h2
  have hx24r : (181298436859805366047/4096000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (90692122156664932691/2048000000000000000) := imul_nn (181298436859805366047/4096000000000000000) (90692122156664932691/2048000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (293613/1048576) (315667/1048576) hx24r (by norm_num)
  have hd24 := dtrig _ (595/2048) (11027/1048576) (by norm_num) hx24
  have hc24r : (596892209/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4805526911/5000000000) := cos_encl2 _ (595/2048) (isub (596892209/625000000) (4805526911/5000000000) (imul_nn (4790199847/5000000000) (149702023/156250000) pt231.1 hd24.1 (by norm_num)) (imul_px (-602487/200000000) (602487/200000000) pt231.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (2763662043/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (593065949/2000000000) := sin_encl2 _ (595/2048) (iadd (2763662043/10000000000) (593065949/2000000000) (imul_nn (572883339/2000000000) (2864575093/10000000000) pt231.2 hd24.1 (by norm_num)) (imul_px (-25188663/2500000000) (25188663/2500000000) pt231.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (596892209/625000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (4805526911/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (2763662043/10000000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (593065949/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (760415443/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1568988203/10000000000) := imul_nn (760415443/5000000000) (1568988203/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (440098577/10000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (242042521/5000000000) := imul_nn (440098577/10000000000) (242042521/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1902190169/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (1573753813/5000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-786241523/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-86931209/2500000000) := SI_step 23 hI23 hi24 (by norm_num)
  have hL25 := logb25
  have hp25 : (326171/2097152) ≤ (((25:ℕ)):ℝ)^(-σ) ∧ (((25:ℕ)):ℝ)^(-σ) ≤ (2675825/16777216) := rpow_mid 25 (by norm_num) rp305 rp306 h1 h2
  have hx25r : (22953401147650294129/512000000000000000) ≤ t * Real.log (((25:ℕ)):ℝ) ∧ t * Real.log (((25:ℕ)):ℝ) ≤ (91857059414289478163/2048000000000000000) := imul_nn (22953401147650294129/512000000000000000) (91857059414289478163/2048000000000000000) hT hL25 (by norm_num)
  have hx25 := ared 7 (889779/1048576) (912461/1048576) hx25r (by norm_num)
  have hd25 := dtrig _ (55/64) (11341/1048576) (by norm_num) hx25
  have hc25r : (6446806787/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (330551559/500000000) := cos_encl2 _ (55/64) (isub (6446806787/10000000000) (330551559/500000000) (imul_nn (6528728043/10000000000) (1632277481/2500000000) pt232.1 hd25.1 (by norm_num)) (imul_px (-10240157/1250000000) (10240157/1250000000) pt232.2 hd25.2 (by norm_num)) (by norm_num))
  have hs25r : (468955439/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (764496279/1000000000) := sin_encl2 _ (55/64) (iadd (468955439/625000000) (764496279/1000000000) (imul_nn (7573903399/10000000000) (1514869283/2000000000) pt232.2 hd25.1 (by norm_num)) (imul_px (-564931/80000000) (564931/80000000) pt232.1 hd25.2 (by norm_num)) (by norm_num))
  have hc25 : (6446806787/10000000000) ≤ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((25:ℕ)):ℝ)) ≤ (330551559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc25r; exact hc25r
  have hs25 : (468955439/625000000) ≤ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((25:ℕ)):ℝ)) ≤ (764496279/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs25r; exact hs25r
  have hr25 : (501337389/5000000000) ≤ rr 25 σ t ∧ rr 25 σ t ≤ (263600983/2500000000) := imul_nn (501337389/5000000000) (263600983/2500000000) hp25 hc25 (by norm_num)
  have hi25 : (1166989627/10000000000) ≤ ii 25 σ t ∧ ii 25 σ t ≤ (1219307337/10000000000) := imul_nn (1166989627/10000000000) (1219307337/10000000000) hp25 hs25 (by norm_num)
  have hS25 : (2904864947/10000000000) ≤ SR 25 σ t ∧ SR 25 σ t ≤ (2100955779/5000000000) := SR_step 24 hS24 hr25 (by norm_num)
  have hI25 : (-405493419/10000000000) ≤ SI 25 σ t ∧ SI 25 σ t ≤ (871582501/10000000000) := SI_step 24 hI24 hi25 (by norm_num)
  have hL26 := logb26
  have hp26 : (637717/4194304) ≤ (((26:ℕ)):ℝ)^(-σ) ∧ (((26:ℕ)):ℝ)^(-σ) ≤ (654159/4194304) := rpow_mid 26 (by norm_num) rp307 rp308 h1 h2
  have hx26r : (185864633204457574239/4096000000000000000) ≤ t * Real.log (((26:ℕ)):ℝ) ∧ t * Real.log (((26:ℕ)):ℝ) ≤ (92976300905544686597/2048000000000000000) := imul_nn (185864633204457574239/4096000000000000000) (92976300905544686597/2048000000000000000) hT hL26 (by norm_num)
  have hx26 := ared 7 (1462559/1048576) (1485537/1048576) hx26r (by norm_num)
  have hd26 := dtrig _ (2879/2048) (11489/1048576) (by norm_num) hx26
  have hc26r : (383671791/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (1750943601/10000000000) := cos_encl2 _ (2879/2048) (isub (383671791/2500000000) (1750943601/10000000000) (imul_nn (65710643/400000000) (164286469/1000000000) pt235.1 hd26.1 (by norm_num)) (imul_px (-108078911/10000000000) (108078911/10000000000) pt235.2 hd26.2 (by norm_num)) (by norm_num))
  have hs26r : (9845534123/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (4941063593/5000000000) := sin_encl2 _ (2879/2048) (iadd (9845534123/10000000000) (4941063593/5000000000) (imul_nn (1972706921/2000000000) (616507919/625000000) pt235.2 hd26.1 (by norm_num)) (imul_px (-9000241/5000000000) (9000241/5000000000) pt235.1 hd26.2 (by norm_num)) (by norm_num))
  have hc26 : (383671791/2500000000) ≤ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((26:ℕ)):ℝ)) ≤ (1750943601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc26r; exact hc26r
  have hs26 : (9845534123/10000000000) ≤ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((26:ℕ)):ℝ)) ≤ (4941063593/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs26r; exact hs26r
  have hr26 : (58334833/2500000000) ≤ rr 26 σ t ∧ rr 26 σ t ≤ (68270893/2500000000) := imul_nn (58334833/2500000000) (68270893/2500000000) hp26 hc26 (by norm_num)
  have hi26 : (299390053/2000000000) ≤ ii 26 σ t ∧ ii 26 σ t ≤ (770626359/5000000000) := imul_nn (299390053/2000000000) (770626359/5000000000) hp26 hs26 (by norm_num)
  have hS26 : (3138204279/10000000000) ≤ SR 26 σ t ∧ SR 26 σ t ≤ (447499513/1000000000) := SR_step 25 hS25 hr26 (by norm_num)
  have hI26 : (545728423/5000000000) ≤ SI 26 σ t ∧ SI 26 σ t ≤ (2412835219/10000000000) := SI_step 25 hI25 hi26 (by norm_num)
  have e1 := imul_py (-192284947/1000000000) (-132392993/1000000000) hM hS26 (by norm_num)
  have e2 := imul_nn (15201254563/10000000000) (3362064387/1000000000) hT hI26 (by norm_num)
  have e3 := icmul (758352829/1250000000) (887521609/1250000000) (((26:ℕ)):ℝ) (by positivity) hr26 (by norm_num)
  have hPR : (773809109/400000000) ≤ PRe 26 σ t ∧ PRe 26 σ t ≤ (9849221703/2500000000) := iadd (773809109/400000000) (9849221703/2500000000) (iadd (13278405093/10000000000) (1614835697/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (43707309449/10000000000) (62354949231/10000000000) hT hS26 (by norm_num)
  have f2 := imul_py (-518382567/5000000000) (-115114589/2500000000) hM hI26 (by norm_num)
  have f3 := icmul (3892070689/1000000000) (10018142667/2500000000) (((26:ℕ)):ℝ) (by positivity) hi26 (by norm_num)
  have hPI : (4095197137/10000000000) ≤ PIm 26 σ t ∧ PIm 26 σ t ≤ (978840299/400000000) := isub (4095197137/10000000000) (978840299/400000000) (isub (8833553561/2000000000) (12678342873/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-58670299/5000000000) (-9844003/1000000000) hM hr26 (by norm_num)
  have u2 := imul_nn (20848760197/10000000000) (5368985451/2500000000) hT hi26 (by norm_num)
  have hY := iadd (20731419599/10000000000) (10688750887/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3249831267/10000000000) (1902584447/5000000000) hT hr26 (by norm_num)
  have v2 := imul_py (-165564257/2500000000) (-631525893/10000000000) hM hi26 (by norm_num)
  have hYI := isub (97033929/250000000) (2233712961/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1944070551397/10000000000) (-388431169629/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (9792766571/5000000000) (10886001587/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-663617163/125000000) (-5664766853/1250000000) hw hr26 (by norm_num)
  have g2 := imul_nn (1465928451/5000000000) (3355615907/10000000000) hwi hi26 (by norm_num)
  have hZ := iadd (-25078758069/5000000000) (-41962518917/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (228503761/5000000000) (14863941/250000000) hwi hr26 (by norm_num)
  have g4 := imul_py (-299630402133/10000000000) (-58146214231/2000000000) hw hi26 (by norm_num)
  have hZI := isub (291188078677/10000000000) (300224959773/10000000000) g3 g4 (by norm_num)
  have hPR2 : (530982223/625000000) ≤ PRe2 26 σ t ∧ PRe2 26 σ t ≤ (28896681761/10000000000) := PRe2_encl 26 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2794779299/10000000000) ≤ PIm2 26 σ t ∧ PIm2 26 σ t ≤ (11746294191/5000000000) := PIm2_encl 26 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (530982223/625000000)^2 ≤ PRe2 26 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2794779299/10000000000)^2 ≤ PIm2 26 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 26 σ t (73/128) (37/64) (28537/2048) (654159/4194304) (530982223/625000000) (2794779299/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp26.2 hdR hdI (by norm_num)

end RB2_H_c72
end EM

#print axioms EM.RB2_H_c72.tile0
#print axioms EM.RB2_H_c72.tile1
#print axioms EM.RB2_H_c72.tile2
#print axioms EM.RB2_H_c72.tile3
#print axioms EM.RB2_H_c72.tile4
#print axioms EM.RB2_H_c72.tile5
#print axioms EM.RB2_H_c72.tile6
#print axioms EM.RB2_H_c72.tile7
#print axioms EM.RB2_H_c72.tile8
#print axioms EM.RB2_H_c72.tile9
